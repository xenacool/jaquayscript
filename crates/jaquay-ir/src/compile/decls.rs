//! Lowering for zone contracts, compositional slices, build profiles, skill chains, and world phases.

use super::*;
use crate::bitset::BitSet256;
use crate::{ir_program::*, ir_values::*};
use jaquay_lang::*;
use std::collections::{BTreeSet, HashMap};

pub(super) fn compile_zone_contract(
    sym: &SymTab,
    prog: &Program,
    plain_ctx: ExprCtx<'_>,
) -> Result<Option<IrZoneContract>, CompileError> {
    let zone_contract = if let Some(zc) = &prog.zone_contract {
        let mut imports = Vec::with_capacity(zc.imports.len());
        for vname in &zc.imports {
            for vid in sym.expand_var_group(vname, false)? {
                if !imports.contains(&vid) {
                    imports.push(vid);
                }
            }
        }
        let mut exports = Vec::with_capacity(zc.exports.len());
        for vname in &zc.exports {
            for vid in sym.expand_var_group(vname, false)? {
                if !exports.contains(&vid) {
                    exports.push(vid);
                }
            }
        }
        let lower_bool_clause = |expr_opt: &Option<Expr>, label: &str| -> Result<Option<IrExpr>, CompileError> {
            match expr_opt {
                Some(e) => {
                    let (ie, ty) = lower_expr(sym, e, plain_ctx)?;
                    if ty != IrType::Bool {
                        return Err(CompileError::Check(format!(
                            "zone '{}' `{label}` must evaluate to bool",
                            zc.name
                        )));
                    }
                    Ok(Some(ie))
                }
                None => Ok(None),
            }
        };
        let assumes_on_entry = lower_bool_clause(&zc.assumes_on_entry, "assumes_on_entry")?;
        let exit_when = lower_bool_clause(&zc.exit_when, "exit_when")?;
        let guarantees_on_exit = lower_bool_clause(&zc.guarantees_on_exit, "guarantees_on_exit")?;
        Some(IrZoneContract {
            name: zc.name.clone(),
            imports,
            exports,
            assumes_on_entry,
            exit_when,
            guarantees_on_exit,
            transitions_to: zc.transitions_to.clone(),
        })
    } else {
        None
    };

    Ok(zone_contract)
}

pub(super) fn compile_slices(
    sym: &SymTab,
    prog: &Program,
) -> Result<Vec<IrSlice>, CompileError> {
    let mut slices = Vec::with_capacity(prog.slices.len());
    let mut slice_names = BTreeSet::new();
    for s in &prog.slices {
        if !slice_names.insert(s.name.clone()) {
            return Err(CompileError::Check(format!(
                "duplicate slice '{}'",
                s.name
            )));
        }
        let mut abstract_vars = Vec::new();
        let mut abstract_mask = BitSet256::EMPTY;
        for vname in &s.abstract_vars {
            let vids = sym.expand_var_group(vname, false).map_err(|_| {
                CompileError::Check(format!(
                    "slice '{}': unknown state variable '{vname}' in abstract list",
                    s.name
                ))
            })?;
            for vid in vids {
                if !abstract_mask.contains(vid as u32) {
                    abstract_mask.set(vid as u32);
                    abstract_vars.push(vid);
                }
            }
        }
        slices.push(IrSlice {
            name: s.name.clone(),
            abstract_vars,
            abstract_mask,
        });
    }

    Ok(slices)
}

pub(super) fn compile_builds(sym: &SymTab, decls: &[BuildDecl]) -> Result<Vec<IrBuildProfile>, CompileError> {
    let mut out = Vec::with_capacity(decls.len());
    let mut seen = BTreeSet::new();
    for (idx, b) in decls.iter().enumerate() {
        if !seen.insert(b.name.clone()) {
            return Err(CompileError::Check(format!(
                "duplicate build profile '{}'",
                b.name
            )));
        }
        let mut by_var: std::collections::BTreeMap<u16, Value> = std::collections::BTreeMap::new();
        for asgn in &b.assignments {
            match &asgn.target {
                BuildAssignTarget::Var(vname) => {
                    if let Some((rec_name, fields)) = sym.record_vars.get(vname) {
                        let rec_fields = sym
                            .records
                            .get(rec_name)
                            .ok_or_else(|| {
                                CompileError::Check(format!(
                                    "build '{}': unknown record type '{rec_name}'",
                                    b.name
                                ))
                            })?;
                        let rec_vals =
                            eval_const_record_init(sym, vname, rec_name, rec_fields, &asgn.value)?;
                        for ((_, vid), val) in fields.iter().zip(rec_vals) {
                            by_var.insert(*vid, val);
                        }
                    } else {
                        let v = sym.lookup_var(vname).map_err(|_| {
                            CompileError::Check(format!(
                                "build '{}': unknown state variable '{vname}'",
                                b.name
                            ))
                        })?;
                        let val = eval_const_init(sym, &v.name, &v.ty, &asgn.value)?;
                        by_var.insert(v.id, val);
                    }
                }
                BuildAssignTarget::Field { var, field } => {
                    let flat = format!("{var}.{field}");
                    let v = sym.lookup_var(&flat).map_err(|_| {
                        CompileError::Check(format!(
                            "build '{}': unknown record/actor field '{flat}'",
                            b.name
                        ))
                    })?;
                    let val = eval_const_init(sym, &v.name, &v.ty, &asgn.value)?;
                    by_var.insert(v.id, val);
                }
                BuildAssignTarget::Index { var, key } => {
                    let v = sym.lookup_var(var).map_err(|_| {
                        CompileError::Check(format!(
                            "build '{}': unknown map variable '{var}'",
                            b.name
                        ))
                    })?;
                    let IrType::Map { key: kid, value: val_ty } = &v.ty else {
                        return Err(CompileError::Check(format!(
                            "build '{}': '{var}' is not a map and cannot be indexed",
                            b.name
                        )));
                    };
                    let kval = eval_const_init(sym, &format!("{var}[key]"), &IrType::Enum(*kid), key)?;
                    let Value::Enum(k_idx) = kval else {
                        unreachable!();
                    };
                    let elem_val = eval_const_init(sym, &format!("{var}[..]"), val_ty, &asgn.value)?;
                    let cur = by_var.get(&v.id).copied().unwrap_or(v.init);
                    let Value::Map(packed) = cur else {
                        unreachable!();
                    };
                    let n = sym.domain_size(val_ty).ok_or_else(|| {
                        CompileError::Check(format!("build '{}': invalid map value domain", b.name))
                    })?;
                    let raw = encode_entry(val_ty, elem_val).ok_or_else(|| {
                        CompileError::Check(format!(
                            "build '{}': value for '{var}[..]' is outside its domain",
                            b.name
                        ))
                    })?;
                    if (raw as u128) >= n {
                        return Err(CompileError::Check(format!(
                            "build '{}': value for '{var}[..]' is outside its domain",
                            b.name
                        )));
                    }
                    let w = sym.entry_bits(val_ty);
                    let sh = shift_for(k_idx, w);
                    let next_packed = jaquay_kernel::v1::apply_masked_update(
                        packed,
                        raw << sh,
                        entry_mask(w) << sh,
                    );
                    by_var.insert(v.id, Value::Map(next_packed));
                }
            }
        }
        out.push(IrBuildProfile {
            id: idx as u16,
            name: b.name.clone(),
            overrides: by_var.into_iter().collect(),
            line: b.line,
            source_file: b.source_file.clone(),
        });
    }
    Ok(out)
}

pub(super) fn compile_chains(sym: &SymTab, decls: &[ChainDecl]) -> Result<Vec<IrSkillChain>, CompileError> {
    let mut out = Vec::with_capacity(decls.len());
    let mut seen = BTreeSet::new();
    let plain_ctx = ExprCtx {
        allow_primed: false,
        allow_old: false,
        quant_env: &[],
        locals: NO_LOCALS,
        let_env: NO_LETS,
        record_lets: NO_RECORD_LETS,
    };
    for (idx, c) in decls.iter().enumerate() {
        if !seen.insert(c.name.clone()) {
            return Err(CompileError::Check(format!(
                "duplicate chain '{}'",
                c.name
            )));
        }
        let mut stages = Vec::with_capacity(c.stages.len());
        for st_expr in &c.stages {
            if let Expr::Call(fname, args) = st_expr
                && (fname == "passive" || fname == "antipassive")
                && args.len() == 1
                && let Expr::Ident(pname) = &args[0]
            {
                let want_kind = if fname == "passive" {
                    PassiveCheckKind::Passive
                } else {
                    PassiveCheckKind::AntiPassive
                };
                let ids: Vec<u16> = sym
                    .passive_checks
                    .iter()
                    .filter(|p| p.kind == want_kind && p.name == *pname)
                    .map(|p| p.id)
                    .collect();
                if ids.is_empty() {
                    return Err(CompileError::Check(format!(
                        "chain '{}': no `<<{fname} {pname} ...>>` declaration found",
                        c.name
                    )));
                }
                stages.push(IrChainStage::PassiveCheck {
                    passive_ids: ids,
                    label: format!("{fname}({pname})"),
                });
                continue;
            }
            if let Expr::Ident(ident) = st_expr
                && !sym.var_by_name.contains_key(ident)
                && !sym.tag_by_name.contains_key(ident)
                && !sym.consts.contains_key(ident)
            {
                let ids: Vec<u16> = sym
                    .passive_checks
                    .iter()
                    .filter(|p| p.name == *ident)
                    .map(|p| p.id)
                    .collect();
                if !ids.is_empty() {
                    stages.push(IrChainStage::PassiveCheck {
                        passive_ids: ids,
                        label: ident.clone(),
                    });
                    continue;
                }
            }
            let (ir_e, ty) = lower_expr(sym, st_expr, plain_ctx)?;
            if ty != IrType::Bool {
                return Err(CompileError::Check(format!(
                    "chain '{}': stage expression must evaluate to bool, got {ty:?}",
                    c.name
                )));
            }
            let label = format!("{st_expr:?}");
            stages.push(IrChainStage::StatePred { expr: ir_e, label });
        }
        out.push(IrSkillChain {
            id: idx as u16,
            name: c.name.clone(),
            stages,
            line: c.line,
            source_file: c.source_file.clone(),
        });
    }
    Ok(out)
}

pub(super) fn synth_phase_enum_name(var_name: &str, existing: &HashMap<String, u16>) -> String {
    let mut pascal = String::new();
    for part in var_name.split('_').filter(|s| !s.is_empty()) {
        let mut chs = part.chars();
        if let Some(first) = chs.next() {
            pascal.push(first.to_ascii_uppercase());
            pascal.extend(chs);
        }
    }
    if pascal.is_empty() {
        pascal = "Phase".to_string();
    }
    let candidate = if pascal == var_name || existing.contains_key(&pascal) {
        format!("{pascal}Phase")
    } else {
        pascal
    };
    if !existing.contains_key(&candidate) {
        return candidate;
    }
    let mut n = 2usize;
    loop {
        let c = format!("{candidate}{n}");
        if !existing.contains_key(&c) {
            return c;
        }
        n += 1;
    }
}

pub(super) fn register_phases(sym: &mut SymTab, phases: &[PhaseDecl]) -> Result<(), CompileError> {
    let mut seen_vars = BTreeSet::new();
    for (pi, ph) in phases.iter().enumerate() {
        if !seen_vars.insert(ph.var_name.clone()) {
            return Err(CompileError::Check(format!(
                "duplicate `phase` declaration for '{}'",
                ph.var_name
            )));
        }
        let pid = sym.phases.len() as u16;
        if let Some(&eid) = sym.phase_synth_enums.get(&pi) {
            if sym.var_by_name.contains_key(&ph.var_name) || sym.record_vars.contains_key(&ph.var_name) {
                return Err(CompileError::Check(format!(
                    "phase '{}': conflicts with existing state variable of the same name",
                    ph.var_name
                )));
            }
            if sym.vars.len() >= MAX_BITSET_BITS {
                return Err(CompileError::Check(format!(
                    "at most {MAX_BITSET_BITS} state variables are supported by the BitSet256 frame mask"
                )));
            }
            let vid = sym.vars.len() as u16;
            sym.var_by_name.insert(ph.var_name.clone(), vid);
            sym.vars.push(IrVar {
                id: vid,
                name: ph.var_name.clone(),
                ty: IrType::Enum(eid),
                init: Value::Enum(0),
                init_choices: Vec::new(),
            });
            let bands = sym.enums[eid as usize]
                .variants
                .iter()
                .enumerate()
                .map(|(i, v)| IrPhaseBand {
                    label: v.clone(),
                    lo: i as i64,
                    hi: i as i64,
                })
                .collect();
            sym.phases.push(IrPhase {
                id: pid,
                var_id: vid,
                var_name: ph.var_name.clone(),
                monotonic: ph.monotonic,
                bands,
                line: ph.line,
                source_file: ph.source_file.clone(),
            });
            continue;
        }

        let v = sym.lookup_var(&ph.var_name).map_err(|_| {
            CompileError::Check(format!(
                "phase '{}': unknown state variable (declare it in `state {{ ... }}` or use shorthand `phase {} {{ P0, P1, ... }};`)",
                ph.var_name, ph.var_name
            ))
        })?.clone();
        let bands = match &v.ty {
            IrType::Enum(eid) => {
                if !ph.thresholds.is_empty() {
                    return Err(CompileError::Check(format!(
                        "phase '{}': `thresholds (...)` is only valid on bounded integer phase variables",
                        ph.var_name
                    )));
                }
                let en = &sym.enums[*eid as usize];
                if en.symmetric {
                    return Err(CompileError::Check(format!(
                        "phase '{}': cannot declare a symmetric enum '{}' as an ordered world phase",
                        ph.var_name, en.name
                    )));
                }
                if en.variants.len() < 2 {
                    return Err(CompileError::Check(format!(
                        "phase '{}': enum '{}' must have at least 2 variants",
                        ph.var_name, en.name
                    )));
                }
                en.variants
                    .iter()
                    .enumerate()
                    .map(|(i, name)| IrPhaseBand {
                        label: name.clone(),
                        lo: i as i64,
                        hi: i as i64,
                    })
                    .collect()
            }
            IrType::IntRange { lo, hi } => {
                if hi <= lo {
                    return Err(CompileError::Check(format!(
                        "phase '{}': integer range [{lo}..{hi}] must span at least 2 values",
                        ph.var_name
                    )));
                }
                if !ph.thresholds.is_empty() {
                    let mut cuts = Vec::with_capacity(ph.thresholds.len());
                    for te in &ph.thresholds {
                        let cut = eval_const_int(sym, te, &format!("phase '{}'", ph.var_name))?;
                        if cut <= *lo || cut > *hi {
                            return Err(CompileError::Check(format!(
                                "phase '{}': threshold {cut} must satisfy {lo} < threshold <= {hi}",
                                ph.var_name
                            )));
                        }
                        if let Some(&prev) = cuts.last()
                            && cut <= prev
                        {
                            return Err(CompileError::Check(format!(
                                "phase '{}': thresholds must be strictly ascending ({prev} followed by {cut})",
                                ph.var_name
                            )));
                        }
                        cuts.push(cut);
                    }
                    let mut out = Vec::with_capacity(cuts.len() + 1);
                    let mut cur_lo = *lo;
                    for &c in &cuts {
                        let label = if cur_lo == *lo {
                            format!("< {c}")
                        } else {
                            format!("{cur_lo}..{}", c - 1)
                        };
                        out.push(IrPhaseBand {
                            label,
                            lo: cur_lo,
                            hi: c - 1,
                        });
                        cur_lo = c;
                    }
                    out.push(IrPhaseBand {
                        label: format!(">= {cur_lo}"),
                        lo: cur_lo,
                        hi: *hi,
                    });
                    out
                } else {
                    let span = (*hi as i128) - (*lo as i128) + 1;
                    if span > 32 {
                        return Err(CompileError::Check(format!(
                            "phase '{}': integer range [{lo}..{hi}] has {span} values (> 32); specify explicit `thresholds (...)`",
                            ph.var_name
                        )));
                    }
                    (*lo..=*hi)
                        .map(|n| IrPhaseBand {
                            label: n.to_string(),
                            lo: n,
                            hi: n,
                        })
                        .collect()
                }
            }
            other => {
                return Err(CompileError::Check(format!(
                    "phase '{}': phase variable must be an enum or bounded int[lo..hi], got {other:?}",
                    ph.var_name
                )));
            }
        };
        sym.phases.push(IrPhase {
            id: pid,
            var_id: v.id,
            var_name: ph.var_name.clone(),
            monotonic: ph.monotonic,
            bands,
            line: ph.line,
            source_file: ph.source_file.clone(),
        });
    }
    Ok(())
}

