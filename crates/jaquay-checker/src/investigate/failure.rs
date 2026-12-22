//! Failure-forward richness classifier and non-terminal respawn-safety audits (`jaquay investigate`).

use super::clues::collect_var_reader_sites;
use super::*;

#[allow(clippy::too_many_arguments)]
fn drops_main_goal_or_uncaught_deadend(
    graph: &StateGraph,
    u: usize,
    v: usize,
    fail_effects: &[EmittedEffect],
    goals: &[AuditedGoal],
    goal_hits: &[Vec<bool>],
    goal_unless_hits: &[Vec<bool>],
    goal_can_reach: &[Vec<bool>],
) -> bool {
    // 1. Drops out of EF(main_goal) for any declared `no_softlock` goal.
    for (idx, g) in goals.iter().enumerate() {
        if !g.is_main_goal {
            continue;
        }
        if !goal_hits[idx][u]
            && !goal_unless_hits[idx][u]
            && !goal_hits[idx][v]
            && !goal_unless_hits[idx][v]
            && goal_can_reach[idx][u]
            && !goal_can_reach[idx][v]
        {
            return true;
        }
    }
    // 2. Dead-end terminal state that satisfies no audited goal/ending and emits no explicit event.
    if graph.edges[v].is_empty() {
        let satisfies_any_goal = goal_hits.iter().any(|h| h[v]);
        if !satisfies_any_goal && fail_effects.is_empty() {
            return true;
        }
    }
    false
}

pub(super) fn audit_failure_forward(
    prog: &CompiledProgram,
    graph: &StateGraph,
    goals: &[AuditedGoal],
    goal_hits: &[Vec<bool>],
    goal_unless_hits: &[Vec<bool>],
    goal_can_reach: &[Vec<bool>],
) -> Vec<FailureForwardAudit> {
    let mut results = Vec::new();

    // 1. Inline checks (`<<white_check>>`, `<<red_check>>`, `<<check>>`).
    for chk in &prog.inline_checks {
        let fail_tag = format!("{}::Fail", chk.name);
        let pass_tag = format!("{}::Pass", chk.name);
        let node = &prog.nodes[chk.node_id as usize];

        let mut static_opens_branch = false;
        for instr in &node.instrs {
            if let DialogueInstr::InlineCheck {
                check_id, fail_pc, ..
            } = instr
                && *check_id == chk.id
                && fail_arm_jumps_or_pauses_statically(prog, chk.node_id, *fail_pc)
            {
                static_opens_branch = true;
            }
        }

        let mut fail_count = 0usize;
        let mut mutates_vars = false;
        let mut opens_branch = static_opens_branch;
        let mut distinct_emit = false;
        let mut terminal_witness: Option<(usize, usize, usize, TransitionLabel)> = None;
        let mut sample_witness: Option<(usize, usize, usize, TransitionLabel)> = None;

        for (u, edges) in graph.edges.iter().enumerate() {
            let su = &graph.states[u];
            let mut pass_emits_for_u: Option<Vec<Vec<EmittedEffect>>> = None;

            for (lbl, v_ref) in edges {
                let v = *v_ref;
                if !label_outcomes(lbl).iter().any(|o| o == &fail_tag) {
                    continue;
                }
                fail_count += 1;
                let sv = &graph.states[v];
                let depth_u = depth_from_root(graph, u);

                if sample_witness
                    .as_ref()
                    .is_none_or(|prev| (depth_u, u, v) < (prev.0, prev.1, prev.2))
                {
                    sample_witness = Some((depth_u, u, v, lbl.clone()));
                }

                if sv.vars != su.vars {
                    mutates_vars = true;
                }
                if sv.dialogue.is_some() && sv.dialogue != su.dialogue {
                    opens_branch = true;
                }

                let fail_effects = effects_for_step(prog, su, lbl);
                if !fail_effects.is_empty() {
                    let pass_sets = pass_emits_for_u.get_or_insert_with(|| {
                        edges
                            .iter()
                            .filter(|(pl, _)| label_outcomes(pl).iter().any(|o| o == &pass_tag))
                            .map(|(pl, _)| effects_for_step(prog, su, pl))
                            .collect()
                    });
                    if pass_sets.is_empty() || pass_sets.iter().any(|pe| pe != &fail_effects) {
                        distinct_emit = true;
                    }
                }

                if drops_main_goal_or_uncaught_deadend(
                    graph,
                    u,
                    v,
                    &fail_effects,
                    goals,
                    goal_hits,
                    goal_unless_hits,
                    goal_can_reach,
                ) && terminal_witness
                    .as_ref()
                    .is_none_or(|prev| (depth_u, u, v) < (prev.0, prev.1, prev.2))
                {
                    terminal_witness = Some((depth_u, u, v, lbl.clone()));
                }
            }
        }

        let kind_label = match chk.kind {
            IrInlineCheckKind::Passive => "inline_passive_check",
            IrInlineCheckKind::Red => "red_check",
            IrInlineCheckKind::White { .. } => "white_check",
        };

        let (classification, witness, detail) = if fail_count == 0 {
            (
                FailureClass::Unreachable,
                None,
                format!("fail arm of `{}` is unreachable in the explored state space", chk.name),
            )
        } else if let Some((_, u, v, lbl)) = terminal_witness {
            (
                FailureClass::TerminalUncaught,
                Some((u, v, lbl)),
                format!(
                    "failing `{}` in node `{}` causes an uncaught terminal lockout / softlock",
                    chk.name, node.title
                ),
            )
        } else if mutates_vars || opens_branch || distinct_emit {
            let mut reasons = Vec::new();
            if mutates_vars {
                reasons.push("mutates world state");
            }
            if opens_branch {
                reasons.push("opens alternate branch/scene");
            }
            if distinct_emit {
                reasons.push("emits distinct consequence");
            }
            (
                FailureClass::Substantive,
                sample_witness.map(|(_, u, v, lbl)| (u, v, lbl)),
                format!(
                    "failing `{}` in node `{}` is failure-forward ({})",
                    chk.name,
                    node.title,
                    reasons.join(", ")
                ),
            )
        } else {
            (
                FailureClass::PureStall,
                sample_witness.map(|(_, u, v, lbl)| (u, v, lbl)),
                format!(
                    "failing `{}` in node `{}` is a pure stall (no world-state mutation, alternate branch, or distinct host consequence)",
                    chk.name, node.title
                ),
            )
        };

        let (witness_trace, trace_replayed) = match witness {
            Some((u, v, lbl)) => reconstruct_transition_trace(prog, graph, u, v, &lbl),
            None => (Vec::new(), true),
        };

        results.push(FailureForwardAudit {
            source_kind: kind_label.into(),
            name: chk.name.clone(),
            location: format!("dialogue:{}", node.title),
            classification,
            reachable_fail_transitions: fail_count,
            mutates_world_state: mutates_vars,
            opens_alternate_branch: opens_branch,
            emits_distinct_consequence: distinct_emit,
            witness_trace,
            trace_replayed,
            detail,
        });
    }

    // 2. Host action failure outcome branches.
    for act in &prog.actions {
        if !act.is_host {
            continue;
        }
        let Some(enum_id) = act.outcome_enum else {
            continue;
        };
        let en = &prog.enums[enum_id as usize];
        for variant in &en.variants {
            if !is_failure_branch_name(variant) {
                continue;
            }
            let mut fail_count = 0usize;
            let mut mutates_vars = false;
            let mut distinct_emit = false;
            let mut terminal_witness: Option<(usize, usize, usize, TransitionLabel)> = None;
            let mut sample_witness: Option<(usize, usize, usize, TransitionLabel)> = None;

            for (u, edges) in graph.edges.iter().enumerate() {
                let su = &graph.states[u];
                let mut non_fail_emits: Option<Vec<Vec<EmittedEffect>>> = None;

                for (lbl, v_ref) in edges {
                    let v = *v_ref;
                    let TransitionLabel::Action {
                        action_id,
                        branch: Some(bname),
                        ..
                    } = lbl
                    else {
                        continue;
                    };
                    if *action_id != act.id || bname != variant {
                        continue;
                    }
                    fail_count += 1;
                    let sv = &graph.states[v];
                    let depth_u = depth_from_root(graph, u);

                    if sample_witness
                        .as_ref()
                        .is_none_or(|prev| (depth_u, u, v) < (prev.0, prev.1, prev.2))
                    {
                        sample_witness = Some((depth_u, u, v, lbl.clone()));
                    }

                    if sv.vars != su.vars {
                        mutates_vars = true;
                    }

                    let fail_effects = effects_for_step(prog, su, lbl);
                    if !fail_effects.is_empty() {
                        let others = non_fail_emits.get_or_insert_with(|| {
                            edges
                                .iter()
                                .filter(|(ol, _)| {
                                    matches!(
                                        ol,
                                        TransitionLabel::Action {
                                            action_id: oa,
                                            branch: Some(ob),
                                            ..
                                        } if *oa == act.id && ob != variant
                                    )
                                })
                                .map(|(ol, _)| effects_for_step(prog, su, ol))
                                .collect()
                        });
                        if others.is_empty() || others.iter().any(|oe| oe != &fail_effects) {
                            distinct_emit = true;
                        }
                    }

                    if drops_main_goal_or_uncaught_deadend(
                        graph,
                        u,
                        v,
                        &fail_effects,
                        goals,
                        goal_hits,
                        goal_unless_hits,
                        goal_can_reach,
                    ) && terminal_witness
                        .as_ref()
                        .is_none_or(|prev| (depth_u, u, v) < (prev.0, prev.1, prev.2))
                    {
                        terminal_witness = Some((depth_u, u, v, lbl.clone()));
                    }
                }
            }

            let full_name = format!("{}::{variant}", act.name);
            let (classification, witness, detail) = if fail_count == 0 {
                (
                    FailureClass::Unreachable,
                    None,
                    format!("host action branch `{full_name}` is unreachable"),
                )
            } else if let Some((_, u, v, lbl)) = terminal_witness {
                (
                    FailureClass::TerminalUncaught,
                    Some((u, v, lbl)),
                    format!("host action branch `{full_name}` causes an uncaught terminal lockout / softlock"),
                )
            } else if mutates_vars || distinct_emit {
                let mut reasons = Vec::new();
                if mutates_vars {
                    reasons.push("mutates world state");
                }
                if distinct_emit {
                    reasons.push("emits distinct consequence");
                }
                (
                    FailureClass::Substantive,
                    sample_witness.map(|(_, u, v, lbl)| (u, v, lbl)),
                    format!(
                        "host action branch `{full_name}` is failure-forward ({})",
                        reasons.join(", ")
                    ),
                )
            } else {
                (
                    FailureClass::PureStall,
                    sample_witness.map(|(_, u, v, lbl)| (u, v, lbl)),
                    format!(
                        "host action branch `{full_name}` is a pure stall (no world-state mutation or distinct host consequence)"
                    ),
                )
            };

            let (witness_trace, trace_replayed) = match witness {
                Some((u, v, lbl)) => reconstruct_transition_trace(prog, graph, u, v, &lbl),
                None => (Vec::new(), true),
            };

            results.push(FailureForwardAudit {
                source_kind: "host_action".into(),
                name: full_name,
                location: format!("action:{}", act.name),
                classification,
                reachable_fail_transitions: fail_count,
                mutates_world_state: mutates_vars,
                opens_alternate_branch: false,
                emits_distinct_consequence: distinct_emit,
                witness_trace,
                trace_replayed,
                detail,
            });
        }
    }

    results
}

#[allow(clippy::too_many_arguments)]
pub(super) fn audit_respawn(
    prog: &CompiledProgram,
    graph: &StateGraph,
    sys_vars: &BTreeSet<u16>,
    explicit_respawn_var: Option<u16>,
    goals: &[AuditedGoal],
    goal_hits: &[Vec<bool>],
    goal_unless_hits: &[Vec<bool>],
    goal_can_reach: &[Vec<bool>],
) -> Option<RespawnAudit> {
    let n = graph.states.len();
    let mut respawn_edges: Vec<(usize, usize, TransitionLabel)> = Vec::new();
    let mut transition_names = BTreeSet::new();
    let mut incremented_ints: BTreeMap<u16, usize> = BTreeMap::new();

    for (u, edges) in graph.edges.iter().enumerate() {
        let su = &graph.states[u];
        for (lbl, v_ref) in edges {
            let v = *v_ref;
            let sv = &graph.states[v];
            let lbl_str = prog.format_label(lbl);
            let matches_explicit = explicit_respawn_var.is_some_and(|rv| {
                matches!(
                    (su.vars[rv as usize], sv.vars[rv as usize]),
                    (Value::Int(a), Value::Int(b)) if b > a
                )
            });
            let matches_name = !matches!(lbl, TransitionLabel::Move { .. }) && is_respawn_name(&lbl_str);
            if matches_explicit || matches_name {
                respawn_edges.push((u, v, lbl.clone()));
                transition_names.insert(lbl_str);
                for var in &prog.vars {
                    if !sys_vars.contains(&var.id)
                        && matches!(var.ty, IrType::IntRange { .. })
                        && let (Value::Int(a), Value::Int(b)) =
                            (su.vars[var.id as usize], sv.vars[var.id as usize])
                        && b > a
                    {
                        *incremented_ints.entry(var.id).or_default() += 1;
                    }
                }
            }
        }
    }

    if respawn_edges.is_empty() && explicit_respawn_var.is_none() {
        return None;
    }

    let counter_id = explicit_respawn_var.or_else(|| {
        incremented_ints
            .iter()
            .max_by_key(|&(&id, &cnt)| {
                let name_bonus = usize::from(is_respawn_name(&prog.vars[id as usize].name));
                (name_bonus, cnt)
            })
            .map(|(&id, _)| id)
    });

    let (counter_var, min_counter, max_counter, downstream_readers) = if let Some(cid) = counter_id
    {
        let mut lo = i64::MAX;
        let mut hi = i64::MIN;
        for st in &graph.states {
            if let Value::Int(val) = st.vars[cid as usize] {
                lo = lo.min(val);
                hi = hi.max(val);
            }
        }
        let readers = collect_var_reader_sites(prog, cid, None);
        (
            Some(prog.vars[cid as usize].name.clone()),
            if lo <= hi { Some(lo) } else { None },
            if lo <= hi { Some(hi) } else { None },
            readers,
        )
    } else {
        (None, None, None, Vec::new())
    };

    // Check 1: Does any respawn transition lock out a main (`no_softlock`) goal?
    let mut lockout_witness: Option<(usize, usize, usize, TransitionLabel)> = None;
    for (u, v, lbl) in &respawn_edges {
        let depth_u = depth_from_root(graph, *u);
        for (idx, g) in goals.iter().enumerate() {
            if !g.is_main_goal {
                continue;
            }
            if !goal_hits[idx][*u]
                && !goal_unless_hits[idx][*u]
                && !goal_hits[idx][*v]
                && !goal_unless_hits[idx][*v]
                && goal_can_reach[idx][*u]
                && !goal_can_reach[idx][*v]
                && lockout_witness
                    .as_ref()
                    .is_none_or(|prev| (depth_u, *u, *v) < (prev.0, prev.1, prev.2))
            {
                lockout_witness = Some((depth_u, *u, *v, lbl.clone()));
            }
        }
    }

    // Check 2: Is any post-respawn state `v` trapped inside a closed region where ONLY respawn
    // transitions (and no non-respawn progress / goal) can ever be reached?
    let is_respawn_edge = |lbl: &TransitionLabel, su: &WorldState, sv: &WorldState| -> bool {
        let lbl_str = prog.format_label(lbl);
        if !matches!(lbl, TransitionLabel::Move { .. }) && is_respawn_name(&lbl_str) {
            return true;
        }
        explicit_respawn_var.is_some_and(|rv| {
            matches!(
                (su.vars[rv as usize], sv.vars[rv as usize]),
                (Value::Int(a), Value::Int(b)) if b > a
            )
        })
    };

    // States from which a non-respawn transition OR any audited goal is reachable:
    let mut escapes = vec![false; n];
    for (sid, esc) in escapes.iter_mut().enumerate().take(n) {
        if goal_hits.iter().any(|h| h[sid]) {
            *esc = true;
            continue;
        }
        let su = &graph.states[sid];
        if graph.edges[sid]
            .iter()
            .any(|(lbl, dst)| !is_respawn_edge(lbl, su, &graph.states[*dst]))
        {
            *esc = true;
        }
    }
    let can_escape = backward_ef(graph, &escapes);

    let mut trap_witness: Option<(usize, usize, usize, TransitionLabel)> = None;
    for (u, v, lbl) in &respawn_edges {
        if !can_escape[*v] {
            let depth_u = depth_from_root(graph, *u);
            if trap_witness
                .as_ref()
                .is_none_or(|prev| (depth_u, *u, *v) < (prev.0, prev.1, prev.2))
            {
                trap_witness = Some((depth_u, *u, *v, lbl.clone()));
            }
        }
    }

    let locks_out_main_goal = lockout_witness.is_some();
    let inescapable_loop = trap_witness.is_some();
    let chosen_witness = lockout_witness.or(trap_witness);
    let (witness_trace, trace_replayed) = match chosen_witness {
        Some((_, u, v, lbl)) => reconstruct_transition_trace(prog, graph, u, v, &lbl),
        None => {
            if let Some(cid) = counter_id
                && let Some(hi) = max_counter
                && let Some(sid) = (0..n)
                    .filter(|&s| graph.states[s].vars[cid as usize] == Value::Int(hi))
                    .min_by_key(|&s| depth_from_root(graph, s))
            {
                reconstruct_verified_trace(prog, graph, sid)
            } else {
                (Vec::new(), true)
            }
        }
    };

    let detail = if locks_out_main_goal {
        "death/respawn transition permanently locks out a main goal".into()
    } else if inescapable_loop {
        "post-respawn state is trapped in an inescapable respawn-only loop".into()
    } else if let (Some(cv), Some(lo), Some(hi)) = (&counter_var, min_counter, max_counter) {
        format!(
            "non-terminal respawn safe across {} transition(s); counter `{cv}` progresses in [{lo}..={hi}] with {} downstream reader(s)",
            transition_names.len(),
            downstream_readers.len()
        )
    } else {
        format!(
            "non-terminal respawn safe across {} transition(s)",
            transition_names.len()
        )
    };

    Some(RespawnAudit {
        transitions: transition_names.into_iter().collect(),
        counter_var,
        min_counter,
        max_counter,
        downstream_readers,
        inescapable_loop,
        locks_out_main_goal,
        witness_trace,
        trace_replayed,
        detail,
    })
}

