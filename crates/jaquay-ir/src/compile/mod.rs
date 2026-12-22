//! JaquayScript compiler lowering surface AST into checked finite-state IR.

mod actors;
mod clocks;
mod consts;
mod decls;
mod dialogue_stmts;
mod expr;
mod props;
mod quant;
mod records;
mod stmts;

use crate::bitset::{BitSet256, MAX_BITSET_BITS};
use crate::{ir_program::*, ir_stmts::*, ir_values::*};
use actors::*;
use clocks::*;
use consts::*;
use decls::*;
use dialogue_stmts::*;
use expr::*;
use jaquay_lang::*;
use props::*;
use quant::*;
use records::*;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashMap};
use stmts::*;
use thiserror::Error;

#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum CompileError {
    #[error("compile error: {0}")]
    Check(String),
}

pub(super) struct SymTab {
    pub(super) consts: HashMap<String, (Value, IrType)>,
    pub(super) pure_defs: HashMap<String, PureDefDecl>,
    pub(super) action_decls: HashMap<String, ActionDecl>,
    pub(super) enums: Vec<IrEnum>,
    pub(super) enum_by_name: HashMap<String, u16>,
    /// Variant name -> (enum_id, variant_id)
    pub(super) variants: HashMap<String, (u16, u16)>,
    /// Declared `record` types: name -> ordered `(field_name, field_ty)` list.
    pub(super) records: HashMap<String, Vec<(String, IrType)>>,
    /// Scalarized record state variables: `var_name -> (record_type_name, [(field_name, var_id)])`.
    pub(super) record_vars: HashMap<String, (String, Vec<(String, u16)>)>,
    /// Correlated multi-variable initial choice groups (for `one_of` on record state vars).
    pub(super) init_groups: Vec<Vec<Vec<(u16, Value)>>>,
    pub(super) regions: Vec<String>,
    pub(super) region_by_name: HashMap<String, u16>,
    pub(super) vars: Vec<IrVar>,
    pub(super) var_by_name: HashMap<String, u16>,
    pub(super) action_by_name: HashMap<String, u16>,
    pub(super) node_by_name: HashMap<String, u16>,
    /// Bitmask of dialogue nodes declared `ambient: true` / `ambient title:`.
    pub(super) ambient_nodes: BitSet256,
    pub(super) events: BTreeSet<String>,
    pub(super) assumptions: Vec<String>,
    pub(super) once_choice_count: u32,
    pub(super) loc_var: Option<u16>,
    /// Bitmask of dialogue nodes observed via `visit_count(Node)`.
    pub(super) visit_counted: Cell<BitSet256>,
    pub(super) visit_tracked: Cell<BitSet256>,
    /// Expansion node counter preventing exponential blowup from nested `let`/`pure def`.
    pub(super) expr_nodes: Cell<usize>,
    pub(super) inline_checks: Vec<IrInlineCheck>,
    pub(super) inline_check_names: BTreeSet<String>,
    pub(super) reaction_tables: Vec<IrReactionTable>,
    pub(super) tags: Vec<IrTag>,
    pub(super) tag_by_name: HashMap<String, u16>,
    pub(super) tag_transitive_deps: Vec<Vec<u16>>,
    pub(super) active_tag_refs: RefCell<BTreeSet<u16>>,
    pub(super) actors: Vec<IrActor>,
    pub(super) actor_by_name: HashMap<String, u16>,
    pub(super) actor_enum_id: Option<u16>,
    pub(super) actor_status_enum_id: Option<u16>,
    pub(super) party_var_id: Option<u16>,
    pub(super) interjections: Vec<IrInterjection>,
    pub(super) slot_hooks: HashMap<String, Vec<InterjectDecl>>,
    pub(super) used_slots: BTreeSet<String>,
    pub(super) phases: Vec<IrPhase>,
    /// Shorthand `phase var { V0, V1, ... }` synthesized enum IDs (`phase_idx -> enum_id`).
    pub(super) phase_synth_enums: HashMap<usize, u16>,
    pub(super) clocks: Vec<IrClock>,
    pub(super) clock_by_name: HashMap<String, u16>,
    pub(super) passive_checks: Vec<IrPassiveCheck>,
}

/// Maximum number of concrete argument tuples a parameterized action may expand to.
pub(super) const MAX_ACTION_ARG_TUPLES: u128 = 4096;
/// Maximum number of concrete initial states produced by `one_of { ... }` initializers.
pub(super) const MAX_INIT_STATES: u128 = 4096;
/// Maximum total IR expression nodes produced during compile-time `let`/`pure def` lowering.
pub(super) const MAX_EXPR_NODES: usize = 65_536;

impl SymTab {
    pub(super) fn lookup_var(&self, name: &str) -> Result<&IrVar, CompileError> {
        let &id = self
            .var_by_name
            .get(name)
            .ok_or_else(|| CompileError::Check(format!("unknown state variable '{name}'")))?;
        Ok(&self.vars[id as usize])
    }

    /// Returns all backing `IrVar` IDs belonging to actor `aid` (plus `party` if `include_party`
    /// and the actor is a companion).
    pub(super) fn actor_var_ids(&self, aid: u16, include_party_if_companion: bool) -> Vec<u16> {
        let a = &self.actors[aid as usize];
        let mut out = vec![a.status_var_id];
        if let Some(lv) = a.loc_var_id {
            out.push(lv);
        }
        if let Some(dv) = a.disposition_var_id {
            out.push(dv);
        }
        if include_party_if_companion
            && a.companion
            && let Some(pvid) = self.party_var_id
        {
            out.push(pvid);
        }
        out
    }

    /// Returns all backing `IrVar` IDs across all actors (plus `party` if present).
    pub(super) fn all_actor_var_ids(&self) -> Vec<u16> {
        let mut out = Vec::new();
        for aid in 0..self.actors.len() {
            out.extend(self.actor_var_ids(aid as u16, false));
        }
        if let Some(pvid) = self.party_var_id {
            out.push(pvid);
        }
        out
    }

    /// Returns all backing `IrVar` IDs belonging to clock `clock_id`.
    pub(super) fn clock_var_ids(&self, clock_id: u16) -> Vec<u16> {
        let clk = &self.clocks[clock_id as usize];
        let mut out = vec![clk.day_var_id, clk.slot_var_id];
        if let Some(fvid) = clk.fatigue_var_id {
            out.push(fvid);
        }
        out
    }

    /// Resolves a single variable, scalarized record, actor, `Actor` wildcard, or clock name into
    /// its backing state variable IDs.
    pub(super) fn expand_var_group(
        &self,
        name: &str,
        include_party_if_companion: bool,
    ) -> Result<Vec<u16>, CompileError> {
        if let Some((_, fields)) = self.record_vars.get(name) {
            return Ok(fields.iter().map(|&(_, vid)| vid).collect());
        }
        if name == "Actor" && !self.actors.is_empty() {
            return Ok(self.all_actor_var_ids());
        }
        if let Some(&aid) = self.actor_by_name.get(name) {
            return Ok(self.actor_var_ids(aid, include_party_if_companion));
        }
        if let Some(&cid) = self.clock_by_name.get(name) {
            return Ok(self.clock_var_ids(cid));
        }
        Ok(vec![self.lookup_var(name)?.id])
    }

    pub(super) fn resolve_modifies_mask(
        &self,
        names: &[String],
        ctx: &str,
    ) -> Result<BitSet256, CompileError> {
        let mut mask = BitSet256::EMPTY;
        for name in names {
            let vids = self.expand_var_group(name, true).map_err(|_| {
                CompileError::Check(format!("{ctx}: unknown variable '{name}' in modifies"))
            })?;
            for vid in vids {
                mask.set(vid as u32);
            }
        }
        Ok(mask)
    }

    pub(super) fn domain_size(&self, ty: &IrType) -> Option<u128> {
        domain_size_with(ty, |eid| self.enums[eid as usize].variants.len(), self.regions.len())
    }

    pub(super) fn entry_bits(&self, ty: &IrType) -> u32 {
        bits_for_domain(self.domain_size(ty).unwrap_or(1))
    }
}

pub(super) type RecordLetBinding = (String, String, Vec<(String, IrExpr, IrType)>);

#[derive(Clone, Copy)]
pub(super) struct ExprCtx<'a> {
    pub(super) allow_primed: bool,
    pub(super) allow_old: bool,
    pub(super) quant_env: &'a [(&'a str, u16)],
    /// Action parameters and `choose`-bound locals, in binding order.
    pub(super) locals: &'a [(String, IrType)],
    /// Hygienic `let` / `pure def` / inlined `do` parameter bindings (already lowered to `IrExpr`).
    pub(super) let_env: &'a [(String, IrExpr, IrType)],
    /// Hygienic record-valued `let` / `pure def` bindings (field name -> lowered IR expr & type).
    pub(super) record_lets: &'a [RecordLetBinding],
}

pub(super) const NO_LOCALS: &[(String, IrType)] = &[];
pub(super) const NO_LETS: &[(String, IrExpr, IrType)] = &[];
pub(super) const NO_RECORD_LETS: &[RecordLetBinding] = &[];

pub fn compile_program(prog: &Program) -> Result<CompiledProgram, CompileError> {
    if prog.regions.len() > MAX_BITSET_BITS {
        return Err(CompileError::Check(format!(
            "at most {MAX_BITSET_BITS} regions are supported by the BitSet256 NavMap mask"
        )));
    }
    if prog.states.len() > MAX_BITSET_BITS {
        return Err(CompileError::Check(format!(
            "at most {MAX_BITSET_BITS} state variables are supported by the BitSet256 frame mask"
        )));
    }
    if prog.nodes.len() > MAX_BITSET_BITS {
        return Err(CompileError::Check(format!(
            "at most {MAX_BITSET_BITS} dialogue nodes are supported by the BitSet256 visited bitset"
        )));
    }

    let mut sym = SymTab {
        consts: HashMap::new(),
        pure_defs: HashMap::new(),
        action_decls: HashMap::new(),
        enums: Vec::new(),
        enum_by_name: HashMap::new(),
        variants: HashMap::new(),
        records: HashMap::new(),
        record_vars: HashMap::new(),
        init_groups: Vec::new(),
        regions: Vec::new(),
        region_by_name: HashMap::new(),
        vars: Vec::new(),
        var_by_name: HashMap::new(),
        action_by_name: HashMap::new(),
        node_by_name: HashMap::new(),
        ambient_nodes: BitSet256::EMPTY,
        events: BTreeSet::new(),
        assumptions: Vec::new(),
        once_choice_count: 0,
        loc_var: None,
        visit_counted: Cell::new(BitSet256::EMPTY),
        visit_tracked: Cell::new(BitSet256::EMPTY),
        expr_nodes: Cell::new(0),
        inline_checks: Vec::new(),
        inline_check_names: BTreeSet::new(),
        reaction_tables: Vec::new(),
        tags: Vec::new(),
        tag_by_name: HashMap::new(),
        tag_transitive_deps: Vec::new(),
        active_tag_refs: RefCell::new(BTreeSet::new()),
        actors: Vec::new(),
        actor_by_name: HashMap::new(),
        actor_enum_id: None,
        actor_status_enum_id: None,
        party_var_id: None,
        interjections: Vec::new(),
        slot_hooks: HashMap::new(),
        used_slots: BTreeSet::new(),
        phases: Vec::new(),
        phase_synth_enums: HashMap::new(),
        clocks: Vec::new(),
        clock_by_name: HashMap::new(),
        passive_checks: Vec::new(),
    };

    // 1. Register enums
    for (i, en) in prog.enums.iter().enumerate() {
        let eid = i as u16;
        if en.variants.is_empty() || en.variants.len() > MAX_BITSET_BITS {
            return Err(CompileError::Check(format!(
                "enum '{}' must have between 1 and {MAX_BITSET_BITS} variants",
                en.name
            )));
        }
        if sym.enum_by_name.insert(en.name.clone(), eid).is_some() {
            return Err(CompileError::Check(format!("duplicate enum '{}'", en.name)));
        }
        for (vi, vname) in en.variants.iter().enumerate() {
            if sym.variants.insert(vname.clone(), (eid, vi as u16)).is_some() {
                return Err(CompileError::Check(format!(
                    "ambiguous or duplicate enum variant '{vname}'"
                )));
            }
        }
        sym.enums.push(IrEnum {
            id: eid,
            name: en.name.clone(),
            variants: en.variants.clone(),
            symmetric: en.symmetric,
        });
    }

    // 2. Register regions
    for (i, r) in prog.regions.iter().enumerate() {
        if sym.region_by_name.insert(r.clone(), i as u16).is_some() {
            return Err(CompileError::Check(format!("duplicate region '{r}'")));
        }
        sym.regions.push(r.clone());
    }

    // 2a. Register built-in `ActorStatus` and `Actor` enums when `actor` declarations exist
    register_actor_enums(&mut sym, &prog.actors)?;

    // 2a2. Register synthesized enums for shorthand `phase <var> { V0, V1, ... };` declarations
    for (pi, ph) in prog.phases.iter().enumerate() {
        if ph.variants.is_empty() {
            continue;
        }
        if ph.variants.len() < 2 {
            return Err(CompileError::Check(format!(
                "phase '{}' must declare at least 2 ordered variants",
                ph.var_name
            )));
        }
        if ph.variants.len() > MAX_BITSET_BITS {
            return Err(CompileError::Check(format!(
                "phase '{}' has more than {MAX_BITSET_BITS} variants",
                ph.var_name
            )));
        }
        let eid = sym.enums.len() as u16;
        let en_name = synth_phase_enum_name(&ph.var_name, &sym.enum_by_name);
        sym.enum_by_name.insert(en_name.clone(), eid);
        for (vi, vname) in ph.variants.iter().enumerate() {
            if sym.variants.insert(vname.clone(), (eid, vi as u16)).is_some() {
                return Err(CompileError::Check(format!(
                    "phase '{}': ambiguous or duplicate variant '{vname}'",
                    ph.var_name
                )));
            }
        }
        sym.enums.push(IrEnum {
            id: eid,
            name: en_name,
            variants: ph.variants.clone(),
            symmetric: false,
        });
        sym.phase_synth_enums.insert(pi, eid);
    }

    // 2b. Validate & resolve `const` declarations (strictly acyclic — Hard-Core I-Q1)
    resolve_consts(&mut sym, &prog.consts)?;

    // 2c. Validate & register `record` declarations (scalarized at state-var declaration time)
    for rec in &prog.records {
        if rec.fields.is_empty() {
            return Err(CompileError::Check(format!(
                "record '{}' must declare at least one field",
                rec.name
            )));
        }
        if sym.enum_by_name.contains_key(&rec.name) || sym.records.contains_key(&rec.name) {
            return Err(CompileError::Check(format!(
                "duplicate type name '{}'",
                rec.name
            )));
        }
        let mut fields = Vec::with_capacity(rec.fields.len());
        let mut seen = BTreeSet::new();
        for f in &rec.fields {
            if !seen.insert(f.name.clone()) {
                return Err(CompileError::Check(format!(
                    "record '{}': duplicate field '{}'",
                    rec.name, f.name
                )));
            }
            if let TypeExpr::Enum(tn) = &f.ty
                && (sym.records.contains_key(tn) || tn == &rec.name)
            {
                return Err(CompileError::Check(format!(
                    "record '{}' field '{}': nested records are not supported",
                    rec.name, f.name
                )));
            }
            let fty = resolve_type(&sym, &f.ty, &format!("record '{}.{}'", rec.name, f.name))?;
            fields.push((f.name.clone(), fty));
        }
        sym.records.insert(rec.name.clone(), fields);
    }

    // 2d. Validate `pure def` declarations (strictly acyclic call graph — Hard-Core I-Q1)
    register_and_check_pure_defs(&mut sym, &prog.pure_defs)?;

    // 3. Register action & node names (for forward references in `enabled`, `visited`, `jump`, `detour`)
    for (i, act) in prog.actions.iter().enumerate() {
        if sym.action_by_name.insert(act.name.clone(), i as u16).is_some() {
            return Err(CompileError::Check(format!(
                "duplicate action '{}'",
                act.name
            )));
        }
        sym.action_decls.insert(act.name.clone(), act.clone());
    }
    check_action_call_graph_acyclic(&prog.actions)?;
    for (i, node) in prog.nodes.iter().enumerate() {
        if sym.node_by_name.insert(node.title.clone(), i as u16).is_some() {
            return Err(CompileError::Check(format!(
                "duplicate dialogue node '{}'",
                node.title
            )));
        }
        if node.ambient {
            sym.ambient_nodes.set(i as u32);
        }
    }

    // 4. Register state variables & evaluate constant / `one_of` initializers
    //    Record state variables are scalarized into one `IrVar` per field (`var.field`).
    let mut loc_var_id = None;
    let mut init_product: u128 = 1;
    for sv in &prog.states {
        if let TypeExpr::Enum(rname) = &sv.ty
            && let Some(rec_fields) = sym.records.get(rname).cloned()
        {
            if sym.var_by_name.contains_key(&sv.name) || sym.record_vars.contains_key(&sv.name) {
                return Err(CompileError::Check(format!(
                    "duplicate state variable '{}'",
                    sv.name
                )));
            }
            if sym.vars.len() + rec_fields.len() > MAX_BITSET_BITS {
                return Err(CompileError::Check(format!(
                    "at most {MAX_BITSET_BITS} state variables (including scalarized record fields) are supported by the BitSet256 frame mask"
                )));
            }
            let raw_inits: Vec<&Expr> = if !sv.init_choices.is_empty() {
                sv.init_choices.iter().collect()
            } else {
                vec![&sv.init]
            };
            let mut evaluated_choices: Vec<Vec<Value>> = Vec::with_capacity(raw_inits.len());
            for ch in raw_inits {
                let vals = eval_const_record_init(&sym, &sv.name, rname, &rec_fields, ch)?;
                if !evaluated_choices.contains(&vals) {
                    evaluated_choices.push(vals);
                }
            }
            init_product = init_product.saturating_mul(evaluated_choices.len() as u128);
            if init_product > MAX_INIT_STATES {
                return Err(CompileError::Check(format!(
                    "state '{}': `one_of` initializers expand to more than {MAX_INIT_STATES} initial states",
                    sv.name
                )));
            }
            let mut field_var_ids = Vec::with_capacity(rec_fields.len());
            for (fi, (fname, fty)) in rec_fields.iter().enumerate() {
                let vid = sym.vars.len() as u16;
                let flat_name = format!("{}.{fname}", sv.name);
                if sym.var_by_name.insert(flat_name.clone(), vid).is_some() {
                    return Err(CompileError::Check(format!(
                        "duplicate state variable '{flat_name}'"
                    )));
                }
                sym.vars.push(IrVar {
                    id: vid,
                    name: flat_name,
                    ty: fty.clone(),
                    init: evaluated_choices[0][fi],
                    init_choices: Vec::new(),
                });
                field_var_ids.push((fname.clone(), vid));
            }
            if evaluated_choices.len() > 1 {
                let group: Vec<Vec<(u16, Value)>> = evaluated_choices
                    .into_iter()
                    .map(|vals| {
                        field_var_ids
                            .iter()
                            .zip(vals)
                            .map(|(&(_, vid), val)| (vid, val))
                            .collect()
                    })
                    .collect();
                sym.init_groups.push(group);
            }
            sym.record_vars
                .insert(sv.name.clone(), (rname.clone(), field_var_ids));
            continue;
        }
        if sym.vars.len() >= MAX_BITSET_BITS {
            return Err(CompileError::Check(format!(
                "at most {MAX_BITSET_BITS} state variables (including scalarized record fields) are supported by the BitSet256 frame mask"
            )));
        }
        let vid = sym.vars.len() as u16;
        let ty = resolve_type(&sym, &sv.ty, &format!("state '{}'", sv.name))?;
        if ty == IrType::Region && (sv.name == "loc" || loc_var_id.is_none()) {
            loc_var_id = Some(vid);
        }
        let (init, init_choices) = if !sv.init_choices.is_empty() {
            let mut vals = Vec::with_capacity(sv.init_choices.len());
            for ch in &sv.init_choices {
                let v = eval_const_init(&sym, &sv.name, &ty, ch)?;
                if !vals.contains(&v) {
                    vals.push(v);
                }
            }
            init_product = init_product.saturating_mul(vals.len() as u128);
            if init_product > MAX_INIT_STATES {
                return Err(CompileError::Check(format!(
                    "state '{}': `one_of` initializers expand to more than {MAX_INIT_STATES} initial states",
                    sv.name
                )));
            }
            let first = vals[0];
            let choices = if vals.len() > 1 { vals } else { Vec::new() };
            (first, choices)
        } else {
            (eval_const_init(&sym, &sv.name, &ty, &sv.init)?, Vec::new())
        };
        if sym.record_vars.contains_key(&sv.name)
            || sym.var_by_name.insert(sv.name.clone(), vid).is_some()
        {
            return Err(CompileError::Check(format!(
                "duplicate state variable '{}'",
                sv.name
            )));
        }
        sym.vars.push(IrVar {
            id: vid,
            name: sv.name.clone(),
            ty,
            init,
            init_choices,
        });
    }

    // 4a. Allocate scalarized per-actor state variables (`Name.status`, `Name.loc`, `Name.disposition`)
    //     and optional shared `party: set<Actor>` AFTER user states so `loc_var_id` stays the player's loc.
    register_actor_vars(&mut sym, &prog.actors)?;

    // 4a2. Register declared world-phase / threshold-cascade variables (`phase ...`)
    register_phases(&mut sym, &prog.phases)?;

    // 4a3. Register declared cyclic time-of-day clocks (`clock Name { ... };`)
    register_clock_vars(&mut sym, &prog.clocks)?;

    // 4b. Validate & lower zero-state-cost `tag` declarations (acyclic DAG, bool type — I-Tag1/I-Tag2)
    sym.loc_var = loc_var_id;
    resolve_tags(&mut sym, &prog.tags)?;

    // 5. Lower NavMap edges (expand bidirectional `<->` into two directed edges)
    let mut nav_edges = Vec::new();
    let plain_ctx = ExprCtx {
        allow_primed: false,
        allow_old: false,
        quant_env: &[],
        locals: NO_LOCALS,
        let_env: NO_LETS,
        record_lets: NO_RECORD_LETS,
    };
    for e in &prog.nav_edges {
        let &from = sym.region_by_name.get(&e.from).ok_or_else(|| {
            CompileError::Check(format!("navmap edge references unknown region '{}'", e.from))
        })?;
        let &to = sym.region_by_name.get(&e.to).ok_or_else(|| {
            CompileError::Check(format!("navmap edge references unknown region '{}'", e.to))
        })?;
        let (guard, ty) = lower_expr(&sym, &e.guard, plain_ctx)?;
        if ty != IrType::Bool {
            return Err(CompileError::Check(format!(
                "navmap edge {} -> {} guard must be bool",
                e.from, e.to
            )));
        }
        nav_edges.push(IrNavEdge {
            from,
            to,
            guard: guard.clone(),
        });
        if e.bidirectional {
            nav_edges.push(IrNavEdge {
                from: to,
                to: from,
                guard,
            });
        }
    }

    // 6. Lower Actions (checking modifies frame & exhaustive host outcomes)
    let mut actions = Vec::new();
    for (i, act) in prog.actions.iter().enumerate() {
        let ctx_label = format!("action '{}'", act.name);
        let modifies_mask = sym.resolve_modifies_mask(&act.modifies, &ctx_label)?;
        let outcome_enum = match &act.outcome_enum {
            Some(en) => Some(*sym.enum_by_name.get(en).ok_or_else(|| {
                CompileError::Check(format!("{ctx_label}: unknown outcome enum '{en}'"))
            })?),
            None => None,
        };
        // Parameters become typed locals visible in requires/ensures/body.
        let mut params = Vec::new();
        let mut locals: Vec<(String, IrType)> = Vec::new();
        let mut tuple_count: u128 = 1;
        for p in &act.params {
            if sym.var_by_name.contains_key(&p.name) {
                return Err(CompileError::Check(format!(
                    "{ctx_label}: parameter '{}' shadows a state variable",
                    p.name
                )));
            }
            if locals.iter().any(|(n, _)| n == &p.name) {
                return Err(CompileError::Check(format!(
                    "{ctx_label}: duplicate parameter '{}'",
                    p.name
                )));
            }
            let pty = resolve_type(&sym, &p.ty, &ctx_label)?;
            let dom = match &pty {
                IrType::Bool | IrType::Enum(_) | IrType::Region => sym.domain_size(&pty),
                IrType::IntRange { .. } => sym.domain_size(&pty).filter(|n| *n <= 64),
                _ => None,
            }
            .ok_or_else(|| {
                CompileError::Check(format!(
                    "{ctx_label}: parameter '{}' must have a finite domain (bool, enum, region, or int range of <= 64 values)",
                    p.name
                ))
            })?;
            tuple_count = tuple_count.saturating_mul(dom);
            if tuple_count > MAX_ACTION_ARG_TUPLES {
                return Err(CompileError::Check(format!(
                    "{ctx_label}: parameters expand to more than {MAX_ACTION_ARG_TUPLES} argument tuples"
                )));
            }
            params.push(IrParam {
                name: p.name.clone(),
                ty: pty.clone(),
            });
            locals.push((p.name.clone(), pty));
        }
        let plain_ctx = ExprCtx {
            locals: &locals,
            ..plain_ctx
        };
        let mut requires = Vec::with_capacity(act.requires.len());
        for clause in &act.requires {
            let (ir_r, ty) = lower_expr(&sym, &clause.expr, plain_ctx)?;
            if ty != IrType::Bool {
                return Err(CompileError::Check(format!(
                    "{ctx_label}: requires must be bool"
                )));
            }
            requires.push(IrRequiresClause {
                expr: ir_r,
                line: clause.line,
                hint: clause.hint.clone(),
            });
        }
        let ensures_ctx = ExprCtx {
            allow_primed: true,
            allow_old: true,
            quant_env: &[],
            locals: &locals,
            let_env: NO_LETS,
            record_lets: NO_RECORD_LETS,
        };
        let ensures = match &act.ensures {
            Some(e) => {
                let (ir_e, ty) = lower_expr(&sym, e, ensures_ctx)?;
                if ty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: ensures must be bool"
                    )));
                }
                Some(ir_e)
            }
            None => None,
        };
        let body = lower_action_stmts(
            &mut sym,
            &act.body,
            modifies_mask,
            outcome_enum,
            &ctx_label,
            &locals,
            NO_LETS,
        )?;
        actions.push(IrAction {
            id: i as u16,
            name: act.name.clone(),
            is_host: act.is_host,
            params,
            outcome_enum,
            requires,
            ensures,
            modifies_mask,
            branch_weights: act.branch_weights.clone(),
            body,
        });
    }

    // 6b. Group decoupled top-level `interject: Actor / at: Slot` hooks by slot name.
    for hook in &prog.interjections {
        sym.slot_hooks
            .entry(hook.slot.clone())
            .or_default()
            .push(hook.clone());
    }

    // 7. Lower Yarn Dialogue Nodes into flat instruction streams
    let mut nodes = Vec::new();
    for (i, node) in prog.nodes.iter().enumerate() {
        sym.active_tag_refs.borrow_mut().clear();
        let ctx_label = format!("dialogue node '{}'", node.title);
        if node.ambient && !node.modifies.is_empty() {
            return Err(CompileError::Check(format!(
                "{ctx_label}: ambient read-only dialogue node cannot declare `modifies:`"
            )));
        }
        let location = match &node.location {
            Some(r) => Some(*sym.region_by_name.get(r).ok_or_else(|| {
                CompileError::Check(format!("{ctx_label}: unknown location region '{r}'"))
            })?),
            None => None,
        };
        let modifies_mask = sym.resolve_modifies_mask(&node.modifies, &ctx_label)?;
        let mut requires = Vec::with_capacity(node.requires.len());
        for clause in &node.requires {
            let (ir_r, ty) = lower_expr(&sym, &clause.expr, plain_ctx)?;
            if ty != IrType::Bool {
                return Err(CompileError::Check(format!(
                    "{ctx_label}: requires must be bool"
                )));
            }
            requires.push(IrRequiresClause {
                expr: ir_r,
                line: clause.line,
                hint: clause.hint.clone(),
            });
        }
        let ensures_ctx = ExprCtx {
            allow_primed: true,
            allow_old: true,
            quant_env: &[],
            locals: NO_LOCALS,
            let_env: NO_LETS,
            record_lets: NO_RECORD_LETS,
        };
        let ensures = match &node.ensures {
            Some(e) => {
                let (ir_e, ty) = lower_expr(&sym, e, ensures_ctx)?;
                if ty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: ensures must be bool"
                    )));
                }
                Some(ir_e)
            }
            None => None,
        };
        let decreases = match &node.decreases {
            Some(d) => {
                let (ir_d, ty) = lower_expr(&sym, d, plain_ctx)?;
                if !is_int_type(&ty) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: decreases measure must be an integer expression"
                    )));
                }
                Some(ir_d)
            }
            None => None,
        };
        let mut instrs = Vec::new();
        lower_dialogue_stmts(
            &mut sym,
            &actions,
            i as u16,
            &node.body,
            modifies_mask,
            &ctx_label,
            &mut instrs,
        )?;
        // Implicit trailing `Return` (which exits dialogue if detour stack is empty)
        instrs.push(DialogueInstr::Return);
        if instrs.len() > 128 {
            return Err(CompileError::Check(format!(
                "{ctx_label}: exceeds 128 instructions supported by 15-bit detour return addresses"
            )));
        }
        let direct_tag_refs: Vec<u16> = sym.active_tag_refs.borrow().iter().copied().collect();
        nodes.push(IrDialogueNode {
            id: i as u16,
            title: node.title.clone(),
            ambient: node.ambient,
            location,
            requires,
            ensures,
            modifies_mask,
            instrs,
            decreases,
            counts_visits: false,
            tracks_visited: false,
            loop_group: None,
            direct_tag_refs,
        });
    }

    // 7a. Ensure every top-level `interject: Actor / at: Slot` targets a declared `<<interject_slot>>`.
    for hook in &prog.interjections {
        if !sym.used_slots.contains(&hook.slot) {
            return Err(CompileError::Check(format!(
                "interject '{}' at unknown slot '{}' (no dialogue node declares `<<interject_slot {}>>`)",
                hook.actor, hook.slot, hook.slot
            )));
        }
    }

    // 7b. Static dialogue loop analysis: SCCs of the `<<jump>>`/`<<detour>>` graph.
    // Every node of a cyclic SCC that mentions `decreases` must declare one, so that
    // every loop edge can be checked against a well-founded measure at runtime.
    assign_loop_groups(&mut nodes)?;


    // 8. Lower Properties (Safety, Transition Invariant, DeadlockFree, CTL, LTL+Fairness)
    let properties = compile_properties(&sym, prog, &nodes, plain_ctx)?;

    let zone_contract = compile_zone_contract(&sym, prog, plain_ctx)?;
    let slices = compile_slices(&sym, prog)?;

    let builds = compile_builds(&sym, &prog.builds)?;
    let chains = compile_chains(&sym, &prog.chains)?;

    let counted = sym.visit_counted.get();
    let tracked = sym.visit_tracked.get();
    for n in &mut nodes {
        if n.ambient {
            n.counts_visits = false;
            n.tracks_visited = false;
        } else {
            n.counts_visits = counted.contains(n.id as u32);
            n.tracks_visited = tracked.contains(n.id as u32);
        }
    }

    Ok(CompiledProgram {
        enums: sym.enums,
        regions: sym.regions,
        vars: sym.vars,
        loc_var_id,
        nav_edges,
        actions,
        nodes,
        properties,
        events: sym.events.into_iter().collect(),
        assumptions: sym.assumptions,
        once_choice_count: sym.once_choice_count,
        zone_contract,
        init_groups: sym.init_groups,
        slices,
        inline_checks: sym.inline_checks,
        reaction_tables: sym.reaction_tables,
        tags: sym.tags,
        actors: sym.actors,
        actor_enum_id: sym.actor_enum_id,
        actor_status_enum_id: sym.actor_status_enum_id,
        party_var_id: sym.party_var_id,
        interjections: sym.interjections,
        phases: sym.phases,
        clocks: sym.clocks,
        passive_checks: sym.passive_checks,
        builds,
        chains,
    })
}

