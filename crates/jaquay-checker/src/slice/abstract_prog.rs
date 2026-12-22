//! Sound over-approximate program transformation (`build_abstract_program`) for slices.

use super::{SLICE_TAG_PREFIX, SliceAbstractionReceipt, SliceError};
use jaquay_ir::{
    BitSet256, CompiledProgram, DialogueInstr, IrAction, IrActionStmt, IrChoiceOption,
    IrDialogueNode, IrExpr, IrNavEdge, IrRequiresClause, IrVar, Value,
};
use std::collections::BTreeSet;
use std::ops::ControlFlow;

/// Returns true iff `expr` directly or indirectly reads any variable in `abstract_mask`.
pub(crate) fn expr_depends_on_abstract(
    prog: &CompiledProgram,
    expr: &IrExpr,
    abstract_mask: BitSet256,
    nav_depends_on_abstract: bool,
) -> bool {
    if expr.read_var_mask().intersects(abstract_mask) {
        return true;
    }
    let loc_abstracted = prog
        .loc_var_id
        .is_some_and(|id| abstract_mask.contains(id as u32));
    expr.any_node(|node| match node {
        IrExpr::At(_) => loc_abstracted,
        IrExpr::CanReach(_) => loc_abstracted || nav_depends_on_abstract,
        IrExpr::Adjacent(_, _) | IrExpr::Reachable(_, _) => nav_depends_on_abstract,
        IrExpr::Enabled(aid) => {
            let act = &prog.actions[*aid as usize];
            act.requires.iter().any(|r| {
                expr_depends_on_abstract(prog, &r.expr, abstract_mask, nav_depends_on_abstract)
            })
        }
        _ => false,
    })
}

pub(super) fn abstract_var_names_in_expr(
    prog: &CompiledProgram,
    expr: &IrExpr,
    abstract_mask: BitSet256,
    nav_depends_on_abstract: bool,
) -> Vec<String> {
    let mut names = BTreeSet::new();
    let overlap = expr.read_var_mask().intersect(abstract_mask);
    for bit in overlap.iter_ones() {
        if let Some(v) = prog.vars.get(bit as usize) {
            names.insert(v.name.clone());
        }
    }
    let loc_abstracted = prog
        .loc_var_id
        .is_some_and(|id| abstract_mask.contains(id as u32));
    let _ = expr.try_visit_preorder(&mut |node| {
        match node {
            IrExpr::At(_) | IrExpr::CanReach(_) if loc_abstracted => {
                if let Some(lid) = prog.loc_var_id {
                    names.insert(prog.vars[lid as usize].name.clone());
                }
            }
            IrExpr::Adjacent(_, _) | IrExpr::Reachable(_, _) | IrExpr::CanReach(_)
                if nav_depends_on_abstract =>
            {
                names.insert("<navmap_guard>".into());
            }
            IrExpr::Enabled(aid) => {
                let act = &prog.actions[*aid as usize];
                for r in &act.requires {
                    for n in abstract_var_names_in_expr(
                        prog,
                        &r.expr,
                        abstract_mask,
                        nav_depends_on_abstract,
                    ) {
                        names.insert(n);
                    }
                }
            }
            _ => {}
        }
        ControlFlow::Continue::<()>(())
    });
    names.into_iter().collect()
}

/// Soundly over-approximates a positive boolean guard `expr` so that
/// `eval(expr, s) == true  ==>  eval(over_approx_guard(expr), α(s)) == true`.
///
/// Preserves every concrete conjunct inside `&&` (and concrete disjuncts inside `||` when no
/// disjunct became `true`), only relaxing sub-expressions that actually read abstracted variables.
/// Never recurses inside `Not` (a negated abstracted predicate relaxes directly to `true`).
/// Returns `(relaxed_expr, was_relaxed)`.
fn over_approx_guard(
    prog: &CompiledProgram,
    expr: &IrExpr,
    abstract_mask: BitSet256,
    nav_dep: bool,
) -> (Option<IrExpr>, bool) {
    if !expr_depends_on_abstract(prog, expr, abstract_mask, nav_dep) {
        return (Some(expr.clone()), false);
    }
    match expr {
        IrExpr::Binary(jaquay_lang::BinaryOp::And, a, b) => {
            let (ra, fa) = over_approx_guard(prog, a, abstract_mask, nav_dep);
            let (rb, fb) = over_approx_guard(prog, b, abstract_mask, nav_dep);
            let combined = match (ra, rb) {
                (Some(ea), Some(eb)) => Some(IrExpr::Binary(
                    jaquay_lang::BinaryOp::And,
                    Box::new(ea),
                    Box::new(eb),
                )),
                (Some(ea), None) => Some(ea),
                (None, Some(eb)) => Some(eb),
                (None, None) => None,
            };
            (combined, fa || fb)
        }
        IrExpr::Binary(jaquay_lang::BinaryOp::Or, a, b) => {
            let (ra, fa) = over_approx_guard(prog, a, abstract_mask, nav_dep);
            let (rb, fb) = over_approx_guard(prog, b, abstract_mask, nav_dep);
            match (ra, rb) {
                (Some(ea), Some(eb)) => (
                    Some(IrExpr::Binary(
                        jaquay_lang::BinaryOp::Or,
                        Box::new(ea),
                        Box::new(eb),
                    )),
                    fa || fb,
                ),
                // If either disjunct relaxes to `true`, the whole disjunction is `true`.
                _ => (None, true),
            }
        }
        _ => (None, true),
    }
}

/// Builds a sound over-approximate [`CompiledProgram`] by projecting out every variable in
/// `abstract_mask`, along with an honest [`SliceAbstractionReceipt`].
pub fn build_abstract_program(
    prog: &CompiledProgram,
    abstract_mask: BitSet256,
    slice_name: &str,
) -> Result<(CompiledProgram, SliceAbstractionReceipt), SliceError> {
    let mut abstracted_vars = Vec::new();
    let mut retained_vars = Vec::new();
    for v in &prog.vars {
        if abstract_mask.contains(v.id as u32) {
            abstracted_vars.push(v.name.clone());
        } else {
            retained_vars.push(v.name.clone());
        }
    }

    let loc_abstracted = prog
        .loc_var_id
        .is_some_and(|id| abstract_mask.contains(id as u32));

    let nav_depends_on_abstract = loc_abstracted
        || prog
            .nav_edges
            .iter()
            .any(|e| e.guard.read_var_mask().intersects(abstract_mask));

    let mut over_approximations = Vec::new();
    let mut skipped_assertions = Vec::new();

    // 1. Pin abstracted variables to their canonical init value (collapsing `init_choices`).
    let vars: Vec<IrVar> = prog
        .vars
        .iter()
        .map(|v| {
            let mut copy = v.clone();
            if abstract_mask.contains(v.id as u32) && !copy.init_choices.is_empty() {
                over_approximations.push(format!(
                    "var '{}' init_choices collapsed to canonical initial value",
                    v.name
                ));
                copy.init_choices.clear();
            }
            copy
        })
        .collect();

    // Filter abstracted fields out of correlated `init_groups` and deduplicate identical projections.
    let mut init_groups = Vec::new();
    for group in &prog.init_groups {
        let mut proj_group: Vec<Vec<(u16, Value)>> = Vec::new();
        for choice in group {
            let filtered: Vec<(u16, Value)> = choice
                .iter()
                .copied()
                .filter(|(vid, _)| !abstract_mask.contains(*vid as u32))
                .collect();
            if !filtered.is_empty() && !proj_group.contains(&filtered) {
                proj_group.push(filtered);
            }
        }
        if !proj_group.is_empty() {
            init_groups.push(proj_group);
        }
    }

    // 2. NavMap edges: relax any guard depending on abstracted vars to `true`; if `loc` itself is
    //    abstracted, drop edges (moving is a pure stutter on abstracted `loc`).
    let nav_edges: Vec<IrNavEdge> = if loc_abstracted {
        if !prog.nav_edges.is_empty() {
            over_approximations.push(
                "loc variable abstracted: NavMap edges collapsed to stutter and all location-bound dialogues unlocked".into(),
            );
        }
        Vec::new()
    } else {
        prog.nav_edges
            .iter()
            .map(|e| {
                let mut edge = e.clone();
                let (relaxed, changed) = over_approx_guard(prog, &e.guard, abstract_mask, false);
                if changed {
                    over_approximations.push(format!(
                        "navmap edge {} -> {}: guard relaxed (abstracted sub-condition)",
                        prog.regions[e.from as usize], prog.regions[e.to as usize]
                    ));
                    edge.guard = relaxed.unwrap_or(IrExpr::Const(Value::Bool(true)));
                }
                edge
            })
            .collect()
    };

    // 3. Transform actions (keeping pure-stutter actions intact so non-stutter transition
    //    invariants remain 100% sound!).
    let mut actions = Vec::with_capacity(prog.actions.len());
    for act in &prog.actions {
        let mut reqs: Vec<IrRequiresClause> = Vec::new();
        for (idx, r) in act.requires.iter().enumerate() {
            let (relaxed, changed) =
                over_approx_guard(prog, &r.expr, abstract_mask, nav_depends_on_abstract);
            if changed {
                over_approximations.push(format!(
                    "action '{}' requires clause #{idx} relaxed (abstracted sub-condition)",
                    act.name
                ));
            }
            if let Some(expr) = relaxed {
                reqs.push(IrRequiresClause {
                    expr,
                    line: r.line,
                    hint: r.hint.clone(),
                });
            }
        }
        let ensures = match &act.ensures {
            Some(e)
                if expr_depends_on_abstract(prog, e, abstract_mask, nav_depends_on_abstract) =>
            {
                skipped_assertions.push(format!(
                    "action '{}' ensures clause (references abstracted variable)",
                    act.name
                ));
                None
            }
            other => other.clone(),
        };
        let ctx = format!("action '{}'", act.name);
        let body = abstract_action_stmts(
            prog,
            &act.body,
            abstract_mask,
            nav_depends_on_abstract,
            slice_name,
            &ctx,
            &mut over_approximations,
            &mut skipped_assertions,
        )?;
        actions.push(IrAction {
            id: act.id,
            name: act.name.clone(),
            is_host: act.is_host,
            params: act.params.clone(),
            outcome_enum: act.outcome_enum,
            requires: reqs,
            ensures,
            modifies_mask: act.modifies_mask.diff(abstract_mask),
            branch_weights: act.branch_weights.clone(),
            body,
        });
    }

    // 4. Transform dialogue nodes.
    let loc_init_region = prog.loc_var_id.and_then(|lid| match prog.vars[lid as usize].init {
        Value::Region(r) => Some(r),
        _ => None,
    });
    let mut nodes = Vec::with_capacity(prog.nodes.len());
    for node in &prog.nodes {
        let location = if loc_abstracted && node.location.is_some() {
            loc_init_region
        } else {
            node.location
        };
        let mut reqs: Vec<IrRequiresClause> = Vec::new();
        for (idx, r) in node.requires.iter().enumerate() {
            let (relaxed, changed) =
                over_approx_guard(prog, &r.expr, abstract_mask, nav_depends_on_abstract);
            if changed {
                over_approximations.push(format!(
                    "dialogue '{}' requires clause #{idx} relaxed (abstracted sub-condition)",
                    node.title
                ));
            }
            if let Some(expr) = relaxed {
                reqs.push(IrRequiresClause {
                    expr,
                    line: r.line,
                    hint: r.hint.clone(),
                });
            }
        }
        let ensures = match &node.ensures {
            Some(e)
                if expr_depends_on_abstract(prog, e, abstract_mask, nav_depends_on_abstract) =>
            {
                skipped_assertions.push(format!(
                    "dialogue '{}' ensures clause (references abstracted variable)",
                    node.title
                ));
                None
            }
            other => other.clone(),
        };
        let decreases = match &node.decreases {
            Some(e)
                if expr_depends_on_abstract(prog, e, abstract_mask, nav_depends_on_abstract) =>
            {
                skipped_assertions.push(format!(
                    "dialogue '{}' decreases measure (references abstracted variable)",
                    node.title
                ));
                None
            }
            other => other.clone(),
        };

        let ctx = format!("dialogue '{}'", node.title);
        let mut instrs = Vec::with_capacity(node.instrs.len());
        for (pc, instr) in node.instrs.iter().enumerate() {
            let next_pc = (pc + 1) as u16;
            let mapped = match instr {
                DialogueInstr::Line {
                    speaker,
                    text,
                    interpolations,
                    tags,
                    line_id,
                } => {
                    let safe_interps = interpolations
                        .iter()
                        .map(|ie| {
                            if expr_depends_on_abstract(
                                prog,
                                ie,
                                abstract_mask,
                                nav_depends_on_abstract,
                            ) {
                                IrExpr::Const(Value::Bool(false))
                            } else {
                                ie.clone()
                            }
                        })
                        .collect();
                    DialogueInstr::Line {
                        speaker: speaker.clone(),
                        text: text.clone(),
                        interpolations: safe_interps,
                        tags: tags.clone(),
                        line_id: line_id.clone(),
                    }
                }
                DialogueInstr::Set { var_id, op, expr } => {
                    if abstract_mask.contains(*var_id as u32) {
                        DialogueInstr::Goto(next_pc)
                    } else if expr_depends_on_abstract(
                        prog,
                        expr,
                        abstract_mask,
                        nav_depends_on_abstract,
                    ) {
                        return Err(SliceError::DataflowLeak {
                            slice: slice_name.to_string(),
                            concrete_var: prog.vars[*var_id as usize].name.clone(),
                            abstracted_vars: abstract_var_names_in_expr(
                                prog,
                                expr,
                                abstract_mask,
                                nav_depends_on_abstract,
                            ),
                            context: format!("{ctx} pc {pc}"),
                        });
                    } else {
                        DialogueInstr::Set {
                            var_id: *var_id,
                            op: *op,
                            expr: expr.clone(),
                        }
                    }
                }
                DialogueInstr::SetIndex {
                    var_id,
                    key,
                    op,
                    expr,
                } => {
                    if abstract_mask.contains(*var_id as u32) {
                        DialogueInstr::Goto(next_pc)
                    } else if expr_depends_on_abstract(
                        prog,
                        key,
                        abstract_mask,
                        nav_depends_on_abstract,
                    ) || expr_depends_on_abstract(
                        prog,
                        expr,
                        abstract_mask,
                        nav_depends_on_abstract,
                    ) {
                        let mut deps = abstract_var_names_in_expr(
                            prog,
                            key,
                            abstract_mask,
                            nav_depends_on_abstract,
                        );
                        deps.extend(abstract_var_names_in_expr(
                            prog,
                            expr,
                            abstract_mask,
                            nav_depends_on_abstract,
                        ));
                        deps.sort();
                        deps.dedup();
                        return Err(SliceError::DataflowLeak {
                            slice: slice_name.to_string(),
                            concrete_var: prog.vars[*var_id as usize].name.clone(),
                            abstracted_vars: deps,
                            context: format!("{ctx} pc {pc}"),
                        });
                    } else {
                        DialogueInstr::SetIndex {
                            var_id: *var_id,
                            key: key.clone(),
                            op: *op,
                            expr: expr.clone(),
                        }
                    }
                }
                DialogueInstr::JumpIfFalse { cond, target_pc } => {
                    if expr_depends_on_abstract(prog, cond, abstract_mask, nav_depends_on_abstract)
                    {
                        over_approximations.push(format!(
                            "{ctx} pc {pc}: <<if>> branch over-approximated as atomic nondeterministic branch"
                        ));
                        DialogueInstr::NondetBranch {
                            targets: vec![
                                (format!("{SLICE_TAG_PREFIX}then@{pc}"), next_pc),
                                (format!("{SLICE_TAG_PREFIX}else@{pc}"), *target_pc),
                            ],
                        }
                    } else {
                        DialogueInstr::JumpIfFalse {
                            cond: cond.clone(),
                            target_pc: *target_pc,
                        }
                    }
                }
                DialogueInstr::Choice { options } => {
                    let mapped_opts = options
                        .iter()
                        .map(|opt| {
                            let cond = match &opt.cond {
                                Some(c) => {
                                    let (relaxed, changed) = over_approx_guard(
                                        prog,
                                        c,
                                        abstract_mask,
                                        nav_depends_on_abstract,
                                    );
                                    if changed {
                                        over_approximations.push(format!(
                                            "{ctx} choice '{}': condition relaxed (abstracted sub-condition)",
                                            opt.label
                                        ));
                                    }
                                    relaxed
                                }
                                None => None,
                            };
                            IrChoiceOption {
                                label: opt.label.clone(),
                                cond,
                                once_bit: opt.once_bit,
                                check_id: opt.check_id,
                                target_pc: opt.target_pc,
                            }
                        })
                        .collect();
                    DialogueInstr::Choice {
                        options: mapped_opts,
                    }
                }
                DialogueInstr::DoActionWith { action_id, args } => {
                    let act_abs = &actions[*action_id as usize];
                    let has_abstract_arg = args.iter().any(|a| {
                        expr_depends_on_abstract(prog, a, abstract_mask, nav_depends_on_abstract)
                    });
                    if has_abstract_arg {
                        if act_abs.body.is_empty() && act_abs.ensures.is_none() {
                            DialogueInstr::Goto(next_pc)
                        } else {
                            let mut deps = Vec::new();
                            for a in args {
                                deps.extend(abstract_var_names_in_expr(
                                    prog,
                                    a,
                                    abstract_mask,
                                    nav_depends_on_abstract,
                                ));
                            }
                            deps.sort();
                            deps.dedup();
                            return Err(SliceError::DataflowLeak {
                                slice: slice_name.to_string(),
                                concrete_var: format!("<<do {}(...)>>", act_abs.name),
                                abstracted_vars: deps,
                                context: format!("{ctx} pc {pc}"),
                            });
                        }
                    } else {
                        DialogueInstr::DoActionWith {
                            action_id: *action_id,
                            args: args.clone(),
                        }
                    }
                }
                DialogueInstr::Assert(e) => {
                    if expr_depends_on_abstract(prog, e, abstract_mask, nav_depends_on_abstract) {
                        skipped_assertions.push(format!(
                            "{ctx} pc {pc}: <<assert>> skipped (references abstracted variable)"
                        ));
                        DialogueInstr::Goto(next_pc)
                    } else {
                        DialogueInstr::Assert(e.clone())
                    }
                }
                DialogueInstr::Assume(e) => {
                    if expr_depends_on_abstract(prog, e, abstract_mask, nav_depends_on_abstract) {
                        over_approximations.push(format!(
                            "{ctx} pc {pc}: <<assume>> dropped so concrete paths are never pruned"
                        ));
                        DialogueInstr::Goto(next_pc)
                    } else {
                        DialogueInstr::Assume(e.clone())
                    }
                }
                DialogueInstr::Emit { name, args } => {
                    let mapped_args = args
                        .iter()
                        .map(|a| match a {
                            jaquay_ir::IrEmitArg::Str(s) => jaquay_ir::IrEmitArg::Str(s.clone()),
                            jaquay_ir::IrEmitArg::Expr { expr, ty } => {
                                if expr_depends_on_abstract(
                                    prog,
                                    expr,
                                    abstract_mask,
                                    nav_depends_on_abstract,
                                ) {
                                    jaquay_ir::IrEmitArg::Str("<abstracted>".into())
                                } else {
                                    jaquay_ir::IrEmitArg::Expr {
                                        expr: expr.clone(),
                                        ty: ty.clone(),
                                    }
                                }
                            }
                        })
                        .collect();
                    DialogueInstr::Emit {
                        name: name.clone(),
                        args: mapped_args,
                    }
                }
                DialogueInstr::UncoveredMatch { table_id } => {
                    if let Some(table_name) = match_table_depends_on_abstract(
                        prog,
                        *table_id,
                        abstract_mask,
                        nav_depends_on_abstract,
                    ) {
                        let note = format!(
                            "{ctx} pc {pc}: `UncoveredMatch` for `{table_name}` skipped (match scrutinee references abstracted variable)"
                        );
                        skipped_assertions.push(note.clone());
                        over_approximations.push(note);
                        DialogueInstr::Goto(next_pc)
                    } else {
                        DialogueInstr::UncoveredMatch {
                            table_id: *table_id,
                        }
                    }
                }
                DialogueInstr::Goto(_)
                | DialogueInstr::JumpNode(_)
                | DialogueInstr::DetourNode { .. }
                | DialogueInstr::Return
                | DialogueInstr::Stop
                | DialogueInstr::DoAction(_)
                | DialogueInstr::NondetBranch { .. }
                | DialogueInstr::InlineCheck { .. }
                | DialogueInstr::RecordMatchArm { .. }
                | DialogueInstr::RecordInterjection { .. }
                | DialogueInstr::RecordPassiveCheck { .. }
                | DialogueInstr::GuardOnce { .. } => instr.clone(),
            };
            instrs.push(mapped);
        }

        nodes.push(IrDialogueNode {
            id: node.id,
            title: node.title.clone(),
            ambient: node.ambient,
            location,
            requires: reqs,
            ensures,
            modifies_mask: node.modifies_mask.diff(abstract_mask),
            instrs,
            decreases,
            counts_visits: node.counts_visits,
            tracks_visited: node.tracks_visited,
            loop_group: node.loop_group,
            direct_tag_refs: node.direct_tag_refs.clone(),
        });
    }

    let mut inline_checks = Vec::with_capacity(prog.inline_checks.len());
    for chk in &prog.inline_checks {
        let mut copy = chk.clone();
        if let jaquay_ir::IrInlineCheckKind::White {
            watermark,
            reopen_triggers,
        } = &chk.kind
        {
            let dep = expr_depends_on_abstract(prog, watermark, abstract_mask, nav_depends_on_abstract)
                || reopen_triggers.iter().any(|tr| match tr {
                    jaquay_ir::IrReopenTrigger::Bool(e) | jaquay_ir::IrReopenTrigger::Int(e) => {
                        expr_depends_on_abstract(prog, e, abstract_mask, nav_depends_on_abstract)
                    }
                });
            if dep {
                over_approximations.push(format!(
                    "white check '{}': watermark or reopen_on references abstracted variable — lock relaxed to Passive (always retryable) in slice",
                    chk.name
                ));
                copy.kind = jaquay_ir::IrInlineCheckKind::Passive;
            }
        }
        inline_checks.push(copy);
    }

    let abs_builds: Vec<jaquay_ir::IrBuildProfile> = prog
        .builds
        .iter()
        .map(|b| jaquay_ir::IrBuildProfile {
            id: b.id,
            name: b.name.clone(),
            overrides: b
                .overrides
                .iter()
                .filter(|&&(vid, _)| !abstract_mask.contains(vid as u32))
                .copied()
                .collect(),
            line: b.line,
            source_file: b.source_file.clone(),
        })
        .collect();

    let abs_prog = CompiledProgram {
        enums: prog.enums.clone(),
        regions: prog.regions.clone(),
        vars,
        loc_var_id: prog.loc_var_id,
        nav_edges,
        actions,
        nodes,
        properties: prog.properties.clone(),
        events: prog.events.clone(),
        assumptions: prog.assumptions.clone(),
        once_choice_count: prog.once_choice_count,
        zone_contract: None,
        init_groups,
        slices: Vec::new(),
        inline_checks,
        reaction_tables: prog.reaction_tables.clone(),
        tags: prog.tags.clone(),
        actors: prog.actors.clone(),
        actor_enum_id: prog.actor_enum_id,
        actor_status_enum_id: prog.actor_status_enum_id,
        party_var_id: prog.party_var_id,
        interjections: prog.interjections.clone(),
        phases: prog.phases.clone(),
        clocks: prog.clocks.clone(),
        passive_checks: prog.passive_checks.clone(),
        builds: abs_builds,
        chains: prog.chains.clone(),
    };

    let receipt = SliceAbstractionReceipt {
        slice_name: slice_name.to_string(),
        abstracted_vars,
        retained_vars,
        over_approximations,
        skipped_assertions,
    };

    Ok((abs_prog, receipt))
}

#[allow(clippy::too_many_arguments)]
fn abstract_action_stmts(
    prog: &CompiledProgram,
    stmts: &[IrActionStmt],
    abstract_mask: BitSet256,
    nav_dep: bool,
    slice_name: &str,
    ctx: &str,
    over_approximations: &mut Vec<String>,
    skipped_assertions: &mut Vec<String>,
) -> Result<Vec<IrActionStmt>, SliceError> {
    let mut out = Vec::with_capacity(stmts.len());
    for stmt in stmts {
        match stmt {
            IrActionStmt::Assign { var_id, op, expr } => {
                if abstract_mask.contains(*var_id as u32) {
                    // Drop write to abstracted var (stutter).
                } else if expr_depends_on_abstract(prog, expr, abstract_mask, nav_dep) {
                    return Err(SliceError::DataflowLeak {
                        slice: slice_name.to_string(),
                        concrete_var: prog.vars[*var_id as usize].name.clone(),
                        abstracted_vars: abstract_var_names_in_expr(
                            prog,
                            expr,
                            abstract_mask,
                            nav_dep,
                        ),
                        context: ctx.to_string(),
                    });
                } else {
                    out.push(IrActionStmt::Assign {
                        var_id: *var_id,
                        op: *op,
                        expr: expr.clone(),
                    });
                }
            }
            IrActionStmt::AssignIndex {
                var_id,
                key,
                op,
                expr,
            } => {
                if abstract_mask.contains(*var_id as u32) {
                    // Drop write to abstracted map var.
                } else if expr_depends_on_abstract(prog, key, abstract_mask, nav_dep)
                    || expr_depends_on_abstract(prog, expr, abstract_mask, nav_dep)
                {
                    let mut deps =
                        abstract_var_names_in_expr(prog, key, abstract_mask, nav_dep);
                    deps.extend(abstract_var_names_in_expr(
                        prog,
                        expr,
                        abstract_mask,
                        nav_dep,
                    ));
                    deps.sort();
                    deps.dedup();
                    return Err(SliceError::DataflowLeak {
                        slice: slice_name.to_string(),
                        concrete_var: prog.vars[*var_id as usize].name.clone(),
                        abstracted_vars: deps,
                        context: ctx.to_string(),
                    });
                } else {
                    out.push(IrActionStmt::AssignIndex {
                        var_id: *var_id,
                        key: key.clone(),
                        op: *op,
                        expr: expr.clone(),
                    });
                }
            }
            IrActionStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let t = abstract_action_stmts(
                    prog,
                    then_body,
                    abstract_mask,
                    nav_dep,
                    slice_name,
                    ctx,
                    over_approximations,
                    skipped_assertions,
                )?;
                let e = abstract_action_stmts(
                    prog,
                    else_body,
                    abstract_mask,
                    nav_dep,
                    slice_name,
                    ctx,
                    over_approximations,
                    skipped_assertions,
                )?;
                if t.is_empty() && e.is_empty() {
                    // Both branches only touched abstracted vars -> pure stutter.
                } else if expr_depends_on_abstract(prog, cond, abstract_mask, nav_dep) {
                    over_approximations.push(format!(
                        "{ctx}: `if` condition over-approximated as nondeterministic branch"
                    ));
                    out.push(IrActionStmt::Nondet {
                        branches: vec![
                            (format!("{SLICE_TAG_PREFIX}then"), t),
                            (format!("{SLICE_TAG_PREFIX}else"), e),
                        ],
                    });
                } else {
                    out.push(IrActionStmt::If {
                        cond: cond.clone(),
                        then_body: t,
                        else_body: e,
                    });
                }
            }
            IrActionStmt::Choose {
                var,
                enum_id,
                is_region,
                cond,
                body,
                else_body,
            } => {
                let b = abstract_action_stmts(
                    prog,
                    body,
                    abstract_mask,
                    nav_dep,
                    slice_name,
                    ctx,
                    over_approximations,
                    skipped_assertions,
                )?;
                let eb = match else_body {
                    Some(els) => Some(abstract_action_stmts(
                        prog,
                        els,
                        abstract_mask,
                        nav_dep,
                        slice_name,
                        ctx,
                        over_approximations,
                        skipped_assertions,
                    )?),
                    None => None,
                };
                let cond_abs = cond
                    .as_ref()
                    .is_some_and(|c| expr_depends_on_abstract(prog, c, abstract_mask, nav_dep));
                if b.is_empty() && eb.as_ref().is_none_or(|v| v.is_empty()) && cond_abs {
                    over_approximations.push(format!(
                        "{ctx}: `choose {var}` over abstracted condition only modified abstracted vars"
                    ));
                } else if cond_abs {
                    over_approximations.push(format!(
                        "{ctx}: `choose {var}` filter relaxed (condition references abstracted variable)"
                    ));
                    let choose_some = IrActionStmt::Choose {
                        var: var.clone(),
                        enum_id: *enum_id,
                        is_region: *is_region,
                        cond: None,
                        body: b,
                        else_body: None,
                    };
                    if let Some(els) = eb {
                        out.push(IrActionStmt::Nondet {
                            branches: vec![
                                (format!("{SLICE_TAG_PREFIX}choose_some"), vec![choose_some]),
                                (format!("{SLICE_TAG_PREFIX}choose_none"), els),
                            ],
                        });
                    } else {
                        out.push(choose_some);
                    }
                } else {
                    out.push(IrActionStmt::Choose {
                        var: var.clone(),
                        enum_id: *enum_id,
                        is_region: *is_region,
                        cond: cond.clone(),
                        body: b,
                        else_body: eb,
                    });
                }
            }
            IrActionStmt::Sample {
                var,
                pool_var_id,
                enum_id,
                cond,
                body,
                else_body,
            } => {
                let b = abstract_action_stmts(
                    prog,
                    body,
                    abstract_mask,
                    nav_dep,
                    slice_name,
                    ctx,
                    over_approximations,
                    skipped_assertions,
                )?;
                let eb = match else_body {
                    Some(els) => Some(abstract_action_stmts(
                        prog,
                        els,
                        abstract_mask,
                        nav_dep,
                        slice_name,
                        ctx,
                        over_approximations,
                        skipped_assertions,
                    )?),
                    None => None,
                };
                let pool_abs = abstract_mask.contains(*pool_var_id as u32);
                let cond_abs = cond
                    .as_ref()
                    .is_some_and(|c| expr_depends_on_abstract(prog, c, abstract_mask, nav_dep));
                if pool_abs {
                    if b.is_empty() && eb.as_ref().is_none_or(|v| v.is_empty()) {
                        // Only mutated abstracted pool/vars -> stutter.
                    } else {
                        over_approximations.push(format!(
                            "{ctx}: `sample {var}` from abstracted pool '{}' over-approximated via unconstrained `choose`",
                            prog.vars[*pool_var_id as usize].name
                        ));
                        let choose_any = IrActionStmt::Choose {
                            var: var.clone(),
                            enum_id: *enum_id,
                            is_region: false,
                            cond: None,
                            body: b,
                            else_body: None,
                        };
                        if let Some(els) = eb {
                            out.push(IrActionStmt::Nondet {
                                branches: vec![
                                    (format!("{SLICE_TAG_PREFIX}sample_some"), vec![choose_any]),
                                    (format!("{SLICE_TAG_PREFIX}sample_empty"), els),
                                ],
                            });
                        } else {
                            out.push(choose_any);
                        }
                    }
                } else if cond_abs {
                    over_approximations.push(format!(
                        "{ctx}: `sample {var}` filter relaxed (condition references abstracted variable)"
                    ));
                    let sample_any = IrActionStmt::Sample {
                        var: var.clone(),
                        pool_var_id: *pool_var_id,
                        enum_id: *enum_id,
                        cond: None,
                        body: b,
                        else_body: None,
                    };
                    if let Some(els) = eb {
                        out.push(IrActionStmt::Nondet {
                            branches: vec![
                                (format!("{SLICE_TAG_PREFIX}sample_some"), vec![sample_any]),
                                (format!("{SLICE_TAG_PREFIX}sample_none"), els),
                            ],
                        });
                    } else {
                        out.push(sample_any);
                    }
                } else {
                    out.push(IrActionStmt::Sample {
                        var: var.clone(),
                        pool_var_id: *pool_var_id,
                        enum_id: *enum_id,
                        cond: cond.clone(),
                        body: b,
                        else_body: eb,
                    });
                }
            }
            IrActionStmt::Nondet { branches } => {
                let mut mapped = Vec::with_capacity(branches.len());
                for (name, body) in branches {
                    let b = abstract_action_stmts(
                        prog,
                        body,
                        abstract_mask,
                        nav_dep,
                        slice_name,
                        ctx,
                        over_approximations,
                        skipped_assertions,
                    )?;
                    mapped.push((name.clone(), b));
                }
                out.push(IrActionStmt::Nondet { branches: mapped });
            }
            IrActionStmt::MatchOutcome { arms } => {
                let mut mapped = Vec::with_capacity(arms.len());
                for (name, body) in arms {
                    let b = abstract_action_stmts(
                        prog,
                        body,
                        abstract_mask,
                        nav_dep,
                        slice_name,
                        ctx,
                        over_approximations,
                        skipped_assertions,
                    )?;
                    mapped.push((name.clone(), b));
                }
                out.push(IrActionStmt::MatchOutcome { arms: mapped });
            }
            IrActionStmt::Emit { name, args } => {
                let mapped_args = args
                    .iter()
                    .map(|a| match a {
                        jaquay_ir::IrEmitArg::Str(s) => jaquay_ir::IrEmitArg::Str(s.clone()),
                        jaquay_ir::IrEmitArg::Expr { expr, ty } => {
                            if expr_depends_on_abstract(prog, expr, abstract_mask, nav_dep) {
                                jaquay_ir::IrEmitArg::Str("<abstracted>".into())
                            } else {
                                jaquay_ir::IrEmitArg::Expr {
                                    expr: expr.clone(),
                                    ty: ty.clone(),
                                }
                            }
                        }
                    })
                    .collect();
                out.push(IrActionStmt::Emit {
                    name: name.clone(),
                    args: mapped_args,
                });
            }
            IrActionStmt::RecordMatchArm { table_id, arm_idx } => {
                out.push(IrActionStmt::RecordMatchArm {
                    table_id: *table_id,
                    arm_idx: *arm_idx,
                });
            }
            IrActionStmt::UncoveredMatch { table_id } => {
                if let Some(table_name) =
                    match_table_depends_on_abstract(prog, *table_id, abstract_mask, nav_dep)
                {
                    let note = format!(
                        "{ctx}: `UncoveredMatch` for `{table_name}` skipped (match scrutinee references abstracted variable)"
                    );
                    skipped_assertions.push(note.clone());
                    over_approximations.push(note);
                } else {
                    out.push(IrActionStmt::UncoveredMatch {
                        table_id: *table_id,
                    });
                }
            }
            IrActionStmt::Assert(e) => {
                if expr_depends_on_abstract(prog, e, abstract_mask, nav_dep) {
                    skipped_assertions.push(format!(
                        "{ctx}: `assert` skipped (references abstracted variable)"
                    ));
                } else {
                    out.push(IrActionStmt::Assert(e.clone()));
                }
            }
            IrActionStmt::Assume(e) => {
                if expr_depends_on_abstract(prog, e, abstract_mask, nav_dep) {
                    over_approximations.push(format!(
                        "{ctx}: `assume` dropped so concrete paths are never pruned"
                    ));
                } else {
                    out.push(IrActionStmt::Assume(e.clone()));
                }
            }
        }
    }
    Ok(out)
}

fn match_table_depends_on_abstract(
    prog: &CompiledProgram,
    table_id: u16,
    abstract_mask: BitSet256,
    nav_dep: bool,
) -> Option<&str> {
    let table = prog.reaction_tables.get(table_id as usize)?;
    if table
        .scrutinees
        .iter()
        .any(|e| expr_depends_on_abstract(prog, e, abstract_mask, nav_dep))
    {
        Some(table.name.as_str())
    } else {
        None
    }
}

