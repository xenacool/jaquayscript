//! Epistemic orphan-clue, Rule-of-Three gate redundancy, and premature-consumption audits.

use super::*;

pub(super) fn collect_var_reader_sites(
    prog: &CompiledProgram,
    var_id: u16,
    exclude_self_action: Option<u16>,
) -> Vec<String> {
    let mut readers = BTreeSet::new();
    let bit = var_id as u32;

    for edge in &prog.nav_edges {
        if edge.guard.read_var_mask().contains(bit) {
            readers.insert(format!(
                "nav:{}->{}",
                prog.regions[edge.from as usize], prog.regions[edge.to as usize]
            ));
        }
    }

    for act in &prog.actions {
        let mut mask = BitSet256::EMPTY;
        if exclude_self_action != Some(act.id) {
            for c in &act.requires {
                mask |= c.expr.read_var_mask();
            }
        }
        if let Some(e) = &act.ensures {
            mask |= e.read_var_mask();
        }
        collect_action_stmt_reads(&act.body, &mut mask);
        if mask.contains(bit) {
            readers.insert(format!("action:{}", act.name));
        }
    }

    for node in &prog.nodes {
        let mut mask = BitSet256::EMPTY;
        for c in &node.requires {
            mask |= c.expr.read_var_mask();
        }
        if let Some(e) = &node.ensures {
            mask |= e.read_var_mask();
        }
        if let Some(d) = &node.decreases {
            mask |= d.read_var_mask();
        }
        for instr in &node.instrs {
            match instr {
                DialogueInstr::Line { interpolations, .. } => {
                    for e in interpolations {
                        mask |= e.read_var_mask();
                    }
                }
                DialogueInstr::Set { expr, .. } => mask |= expr.read_var_mask(),
                DialogueInstr::SetIndex { key, expr, .. } => {
                    mask |= key.read_var_mask();
                    mask |= expr.read_var_mask();
                }
                DialogueInstr::JumpIfFalse { cond, .. }
                | DialogueInstr::Assert(cond)
                | DialogueInstr::Assume(cond) => mask |= cond.read_var_mask(),
                DialogueInstr::DoActionWith { args, .. } => {
                    for a in args {
                        mask |= a.read_var_mask();
                    }
                }
                DialogueInstr::Emit { args, .. } => collect_emit_args_read_vars(args, &mut mask),
                DialogueInstr::Choice { options } => {
                    for opt in options {
                        if let Some(c) = &opt.cond {
                            mask |= c.read_var_mask();
                        }
                    }
                }
                _ => {}
            }
        }
        if mask.contains(bit) {
            readers.insert(format!("dialogue:{}", node.title));
        }
    }

    for chk in &prog.inline_checks {
        let mut mask = BitSet256::EMPTY;
        for r in &chk.prob_rules {
            mask |= r.cond.read_var_mask();
        }
        for m in &chk.modifiers {
            mask |= m.cond.read_var_mask();
        }
        if let IrInlineCheckKind::White {
            watermark,
            reopen_triggers,
        } = &chk.kind
        {
            mask |= watermark.read_var_mask();
            for tr in reopen_triggers {
                match tr {
                    IrReopenTrigger::Bool(e) | IrReopenTrigger::Int(e) => mask |= e.read_var_mask(),
                }
            }
        }
        if mask.contains(bit) {
            readers.insert(format!("check:{}", chk.name));
        }
    }

    for p in &prog.passive_checks {
        if p.guard.read_var_mask().contains(bit) {
            readers.insert(format!("passive:{}", p.name));
        }
    }
    for ij in &prog.interjections {
        if ij.guard.read_var_mask().contains(bit) {
            readers.insert(format!("interject:{}", ij.id));
        }
    }
    for tag in &prog.tags {
        if tag.read_vars.contains(bit) {
            readers.insert(format!("tag:{}", tag.name));
        }
    }
    for prop in &prog.properties {
        let mut mask = BitSet256::EMPTY;
        collect_property_read_vars(prop, &mut mask);
        if mask.contains(bit) {
            readers.insert("property".into());
        }
    }
    for ch in &prog.chains {
        for stg in &ch.stages {
            if let jaquay_ir::IrChainStage::StatePred { expr, .. } = stg
                && expr.read_var_mask().contains(bit)
            {
                readers.insert(format!("chain:{}", ch.name));
            }
        }
    }

    readers.into_iter().collect()
}

fn expr_mentions_enum_variant(expr: &IrExpr, var_id: u16, variant_id: u16) -> bool {
    expr.read_var_mask().contains(var_id as u32)
        && expr.any_node(|node| match node {
            IrExpr::Const(Value::Enum(v)) => *v == variant_id,
            IrExpr::Const(Value::Set(bs)) => bs.contains(variant_id as u32),
            // Card / IsEmpty / Quantifier / SetFilter / Sum over the whole set reads all elements.
            IrExpr::Card(inner) | IrExpr::IsEmpty(inner) => {
                matches!(inner.as_ref(), IrExpr::Var(id) if *id == var_id)
            }
            IrExpr::SetFilter { set, .. } => {
                matches!(set.as_ref(), IrExpr::Var(id) if *id == var_id)
            }
            IrExpr::Sum {
                set: Some(set), ..
            } => matches!(set.as_ref(), IrExpr::Var(id) if *id == var_id),
            _ => false,
        })
}

fn set_member_has_any_downstream_reader(
    prog: &CompiledProgram,
    var_id: u16,
    variant_id: u16,
    writer_actions: &BTreeSet<u16>,
) -> bool {
    for edge in &prog.nav_edges {
        if expr_mentions_enum_variant(&edge.guard, var_id, variant_id) {
            return true;
        }
    }
    for act in &prog.actions {
        if !writer_actions.contains(&act.id)
            && act
                .requires
                .iter()
                .any(|c| expr_mentions_enum_variant(&c.expr, var_id, variant_id))
        {
            return true;
        }
        // Even in a writer action, check if variant is positively required (`variant in set`).
        if writer_actions.contains(&act.id)
            && act
                .requires
                .iter()
                .any(|c| expr_mentions_set_member_positively(&c.expr, var_id, variant_id, true))
        {
            return true;
        }
        if act
            .ensures
            .as_ref()
            .is_some_and(|e| expr_mentions_enum_variant(e, var_id, variant_id))
        {
            return true;
        }
    }
    for node in &prog.nodes {
        if node
            .requires
            .iter()
            .any(|c| expr_mentions_set_member_positively(&c.expr, var_id, variant_id, true))
        {
            return true;
        }
        for instr in &node.instrs {
            match instr {
                DialogueInstr::JumpIfFalse { cond, .. }
                | DialogueInstr::Assert(cond)
                | DialogueInstr::Assume(cond) => {
                    if expr_mentions_enum_variant(cond, var_id, variant_id) {
                        return true;
                    }
                }
                DialogueInstr::Choice { options } => {
                    if options.iter().any(|o| {
                        o.cond
                            .as_ref()
                            .is_some_and(|c| expr_mentions_enum_variant(c, var_id, variant_id))
                    }) {
                        return true;
                    }
                }
                DialogueInstr::Emit { args, .. }
                    if args.iter().any(|a| {
                        matches!(a, IrEmitArg::Expr { expr, .. } if expr_mentions_enum_variant(expr, var_id, variant_id))
                    }) => {
                        return true;
                    }
                _ => {}
            }
        }
    }
    for chk in &prog.inline_checks {
        if chk
            .prob_rules
            .iter()
            .any(|r| expr_mentions_enum_variant(&r.cond, var_id, variant_id))
            || chk
                .modifiers
                .iter()
                .any(|m| expr_mentions_enum_variant(&m.cond, var_id, variant_id))
        {
            return true;
        }
        if let IrInlineCheckKind::White {
            watermark,
            reopen_triggers,
        } = &chk.kind
        {
            if expr_mentions_enum_variant(watermark, var_id, variant_id) {
                return true;
            }
            for tr in reopen_triggers {
                let e = match tr {
                    IrReopenTrigger::Bool(e) | IrReopenTrigger::Int(e) => e,
                };
                if expr_mentions_enum_variant(e, var_id, variant_id) {
                    return true;
                }
            }
        }
    }
    for p in &prog.passive_checks {
        if expr_mentions_enum_variant(&p.guard, var_id, variant_id) {
            return true;
        }
    }
    for ij in &prog.interjections {
        if expr_mentions_enum_variant(&ij.guard, var_id, variant_id) {
            return true;
        }
    }
    for tag in &prog.tags {
        if expr_mentions_enum_variant(&tag.expr, var_id, variant_id) {
            return true;
        }
    }
    for prop in &prog.properties {
        let mut mask = BitSet256::EMPTY;
        collect_property_read_vars(prop, &mut mask);
        if mask.contains(var_id as u32) {
            // Check exact variant mention for reachable/invariant/etc.
            let mentions = match prop {
                IrProperty::Invariant { expr, .. }
                | IrProperty::TransitionInvariant { expr, .. }
                | IrProperty::Reachable { expr, .. }
                | IrProperty::ProbMin { target: expr, .. }
                | IrProperty::ProbMax { target: expr, .. }
                | IrProperty::DeadlineFeasible { target: expr, .. } => {
                    expr_mentions_enum_variant(expr, var_id, variant_id)
                }
                _ => true,
            };
            if mentions {
                return true;
            }
        }
    }
    false
}

pub(super) fn audit_orphan_clues(
    prog: &CompiledProgram,
    graph: &StateGraph,
    sys_vars: &BTreeSet<u16>,
    explicit_clues: Option<&BTreeSet<u16>>,
) -> Vec<OrphanClueFinding> {
    let mut findings = Vec::new();

    for var in &prog.vars {
        if let Some(exp) = explicit_clues {
            if !exp.contains(&var.id) {
                continue;
            }
        } else if sys_vars.contains(&var.id) {
            continue;
        }

        match var.ty {
            IrType::Bool => {
                // Only inspect flags initially false that transition false -> true on some reachable edge.
                if var.init != Value::Bool(false) && explicit_clues.is_none() {
                    continue;
                }
                let mut writers = BTreeSet::new();
                let mut writer_action_ids = BTreeSet::new();
                let mut sole_mutated_somewhere = false;

                for (u, edges) in graph.edges.iter().enumerate() {
                    if graph.states[u].vars[var.id as usize] != Value::Bool(false) {
                        continue;
                    }
                    for (lbl, v_ref) in edges {
                        if graph.states[*v_ref].vars[var.id as usize] == Value::Bool(true) {
                            writers.insert(prog.format_label(lbl));
                            if let TransitionLabel::Action { action_id, .. } = lbl {
                                writer_action_ids.insert(*action_id);
                                let mut wset = BTreeSet::new();
                                collect_action_stmt_writes(
                                    &prog.actions[*action_id as usize].body,
                                    &mut wset,
                                );
                                if wset.len() == 1 && wset.contains(&var.id) {
                                    sole_mutated_somewhere = true;
                                }
                            } else {
                                // Check runtime diff on non-action transitions (e.g. dialogue).
                                let changed_vars = graph.states[u]
                                    .vars
                                    .iter()
                                    .zip(graph.states[*v_ref].vars.iter())
                                    .filter(|(a, b)| a != b)
                                    .count();
                                if changed_vars == 1 {
                                    sole_mutated_somewhere = true;
                                }
                            }
                        }
                    }
                }
                if writers.is_empty() {
                    continue;
                }

                // Skip pure auxiliary side-guards on multi-variable actions unless explicitly listed
                // or clue-named.
                let is_candidate = explicit_clues.is_some()
                    || sole_mutated_somewhere
                    || is_clue_like_name(&var.name);
                if !is_candidate {
                    continue;
                }

                // Check readers excluding only the `!var` self-once-guard on a single writer action.
                let self_act = if writer_action_ids.len() == 1 {
                    writer_action_ids.iter().next().copied()
                } else {
                    None
                };
                let mut readers = collect_var_reader_sites(prog, var.id, self_act);
                // If self_act reads `var` positively (not just `!var`), count it as a reader too.
                if let Some(aid) = self_act
                    && prog.actions[aid as usize]
                        .requires
                        .iter()
                        .any(|c| expr_mentions_bool_positively(&c.expr, var.id, true))
                {
                    readers.push(format!("action:{}", prog.actions[aid as usize].name));
                }
                // Also exclude dialogue self-once-guard where the ONLY reader is the exact dialogue
                // node that sets `var = true` via `!var` guard and nothing else reads it.
                if readers.len() == 1
                    && readers[0].starts_with("dialogue:")
                    && writers
                        .iter()
                        .all(|w| w.contains(&readers[0]["dialogue:".len()..]))
                {
                    let node_title = &readers[0]["dialogue:".len()..];
                    if let Some(node) = prog.nodes.iter().find(|n| n.title == node_title) {
                        let positive_in_node = node
                            .requires
                            .iter()
                            .any(|c| expr_mentions_bool_positively(&c.expr, var.id, true))
                            || node.instrs.iter().any(|ins| match ins {
                                DialogueInstr::JumpIfFalse { cond, .. }
                                | DialogueInstr::Assert(cond)
                                | DialogueInstr::Assume(cond) => {
                                    expr_mentions_bool_positively(cond, var.id, true)
                                }
                                DialogueInstr::Choice { options } => options.iter().any(|o| {
                                    o.cond.as_ref().is_some_and(|c| {
                                        expr_mentions_bool_positively(c, var.id, true)
                                    })
                                }),
                                _ => false,
                            });
                        if !positive_in_node {
                            readers.clear();
                        }
                    }
                }

                if readers.is_empty() {
                    let writer_list: Vec<String> = writers.into_iter().collect();
                    findings.push(OrphanClueFinding {
                        clue: var.name.clone(),
                        writers: writer_list.clone(),
                        detail: format!(
                            "clue flag `{}` is written by [{}] but has zero downstream readers across guards, checks, matches, tags, or properties",
                            var.name,
                            writer_list.join(", ")
                        ),
                    });
                }
            }
            IrType::Set(enum_id) => {
                let en = &prog.enums[enum_id as usize];
                for (v_idx, v_name) in en.variants.iter().enumerate() {
                    let vid = v_idx as u16;
                    let mut writers = BTreeSet::new();
                    let mut writer_actions = BTreeSet::new();
                    for (u, edges) in graph.edges.iter().enumerate() {
                        let Value::Set(bs_u) = graph.states[u].vars[var.id as usize] else {
                            continue;
                        };
                        if bs_u.contains(vid as u32) {
                            continue;
                        }
                        for (lbl, v_ref) in edges {
                            if let Value::Set(bs_v) = graph.states[*v_ref].vars[var.id as usize]
                                && bs_v.contains(vid as u32)
                            {
                                writers.insert(prog.format_label(lbl));
                                if let TransitionLabel::Action { action_id, .. } = lbl {
                                    writer_actions.insert(*action_id);
                                }
                            }
                        }
                    }
                    if writers.is_empty() {
                        continue;
                    }
                    if !set_member_has_any_downstream_reader(prog, var.id, vid, &writer_actions) {
                        let clue_name = format!("{}::{v_name}", var.name);
                        let writer_list: Vec<String> = writers.into_iter().collect();
                        findings.push(OrphanClueFinding {
                            clue: clue_name.clone(),
                            writers: writer_list.clone(),
                            detail: format!(
                                "clue/item `{clue_name}` is acquired by [{}] but never read downstream",
                                writer_list.join(", ")
                            ),
                        });
                    }
                }
            }
            _ => {}
        }
    }

    findings
}

/// Expands an expression into a bounded DNF list of disjuncts (splitting `Or` and distributing
/// `And` over `Or` up to `MAX_DNF_DISJUNCTS`).
fn expand_or_disjuncts(expr: &IrExpr) -> Vec<IrExpr> {
    match expr {
        IrExpr::Binary(BinaryOp::Or, a, b) => {
            let mut left = expand_or_disjuncts(a);
            let right = expand_or_disjuncts(b);
            for d in right {
                if left.len() >= MAX_DNF_DISJUNCTS {
                    break;
                }
                left.push(d);
            }
            left
        }
        IrExpr::Binary(BinaryOp::And, a, b) => {
            let left = expand_or_disjuncts(a);
            let right = expand_or_disjuncts(b);
            if left.len() == 1 && right.len() == 1 {
                return vec![expr.clone()];
            }
            let mut out = Vec::new();
            for l in &left {
                for r in &right {
                    if out.len() >= MAX_DNF_DISJUNCTS {
                        return out;
                    }
                    out.push(IrExpr::Binary(
                        BinaryOp::And,
                        Box::new(l.clone()),
                        Box::new(r.clone()),
                    ));
                }
            }
            out
        }
        _ => vec![expr.clone()],
    }
}

fn is_trivial_true(expr: &IrExpr) -> bool {
    matches!(expr, IrExpr::Const(Value::Bool(true)))
}

fn expr_reads_non_location_var(prog: &CompiledProgram, expr: &IrExpr) -> bool {
    let mask = expr.read_var_mask();
    for v in &prog.vars {
        if prog.loc_var_id == Some(v.id) {
            continue;
        }
        if mask.contains(v.id as u32) {
            return true;
        }
    }
    false
}

pub(super) fn audit_gate_redundancy(
    prog: &CompiledProgram,
    graph: &StateGraph,
    min_paths: usize,
    goals: &[AuditedGoal],
    goal_hits: &[Vec<bool>],
    goal_root_reachable: &[bool],
    nav_cache: &mut NavCache,
) -> Vec<GateRedundancyAudit> {
    let n = graph.states.len();
    let mut audits = Vec::new();
    let mut region_live_path_counts: BTreeMap<u16, usize> = BTreeMap::new();

    // 1. Guarded NavMap target regions (excluding start regions and any open hub region freely
    // reachable from start via unguarded `when true` edges alone).
    if let Some(loc_id) = prog.loc_var_id {
        let mut free_regions: BTreeSet<u16> = (0..graph.num_roots)
            .filter_map(|r| match graph.states[r].vars[loc_id as usize] {
                Value::Region(reg) => Some(reg),
                _ => None,
            })
            .collect();
        let mut fq: VecDeque<u16> = free_regions.iter().copied().collect();
        while let Some(cur_reg) = fq.pop_front() {
            for edge in &prog.nav_edges {
                if edge.from == cur_reg
                    && is_trivial_true(&edge.guard)
                    && free_regions.insert(edge.to)
                {
                    fq.push_back(edge.to);
                }
            }
        }

        for (reg_idx, reg_name) in prog.regions.iter().enumerate() {
            let reg_id = reg_idx as u16;
            if free_regions.contains(&reg_id) {
                continue;
            }
            let incoming: Vec<&jaquay_ir::IrNavEdge> = prog
                .nav_edges
                .iter()
                .filter(|e| e.to == reg_id && e.from != reg_id)
                .collect();
            if incoming.is_empty() {
                continue;
            }
            // Only audit regions that have at least one non-trivial guarded incoming edge.
            if !incoming.iter().any(|e| !is_trivial_true(&e.guard)) {
                continue;
            }

            // Compute states reachable from roots WITHOUT ever visiting `reg_id` first,
            // so post-entry back-edges cannot inflate entry path counts.
            let mut pre_entry = vec![false; n];
            let mut q = VecDeque::new();
            for (r, slot) in pre_entry.iter_mut().enumerate().take(graph.num_roots) {
                if graph.states[r].vars[loc_id as usize] != Value::Region(reg_id) && !*slot {
                    *slot = true;
                    q.push_back(r);
                }
            }
            while let Some(u) = q.pop_front() {
                for (_, dst_ref) in &graph.edges[u] {
                    let dst = *dst_ref;
                    if graph.states[dst].vars[loc_id as usize] != Value::Region(reg_id)
                        && !pre_entry[dst]
                    {
                        pre_entry[dst] = true;
                        q.push_back(dst);
                    }
                }
            }

            let mut live_pathways = Vec::new();
            let mut dead_disjuncts = Vec::new();
            let mut seen_live = HashSet::new();

            for edge in &incoming {
                let from_name = &prog.regions[edge.from as usize];
                // Collect pre-entry states that actually traverse `Move { from, to }`.
                let entry_sources: Vec<usize> = (0..n)
                    .filter(|&u| {
                        pre_entry[u]
                            && graph.edges[u].iter().any(|(lbl, _)| {
                                matches!(lbl, TransitionLabel::Move { from, to } if *from == edge.from && *to == reg_id)
                            })
                    })
                    .collect();

                if is_trivial_true(&edge.guard) {
                    if !entry_sources.is_empty() {
                        let label = format!("{from_name} -> {reg_name} (unguarded)");
                        if seen_live.insert(label.clone()) {
                            live_pathways.push(label);
                        }
                    }
                    continue;
                }

                let disjuncts = expand_or_disjuncts(&edge.guard);
                for d in disjuncts {
                    let d_str = render_expr(prog, &d);
                    let uses_nav_d = expr_uses_nav(&d);
                    let live = entry_sources.iter().any(|&u| {
                        eval_bool_cached(prog, graph, u, &d, uses_nav_d, nav_cache)
                    });
                    if live {
                        let label = format!("{from_name} -> {reg_name} via ({d_str})");
                        if seen_live.insert(label.clone()) {
                            live_pathways.push(label);
                        }
                    } else {
                        dead_disjuncts.push(format!("{from_name} -> {reg_name} via ({d_str})"));
                    }
                }
            }

            let count = live_pathways.len();
            region_live_path_counts.insert(reg_id, count);
            let below_threshold = count > 0 && count < min_paths;
            let detail = if count == 0 {
                format!("guarded region `{reg_name}` has 0 reachable entry pathways")
            } else if below_threshold {
                format!(
                    "guarded region `{reg_name}` has only {count} reachable unlock pathway(s) (below --min-paths {min_paths})"
                )
            } else {
                format!(
                    "guarded region `{reg_name}` has {count} reachable independent unlock pathway(s) (>= {min_paths})"
                )
            };
            audits.push(GateRedundancyAudit {
                gate: format!("region:{reg_name}"),
                gate_kind: "nav_region".into(),
                independent_paths: count,
                min_required: min_paths,
                below_threshold,
                live_pathways,
                dead_disjuncts,
                detail,
            });
        }
    }

    // 2. Audited goals/milestones whose achieving transitions carry non-location guards.
    for (g_idx, goal) in goals.iter().enumerate() {
        if !goal_root_reachable[g_idx] {
            continue;
        }
        let hit_g = &goal_hits[g_idx];

        // Collect all achieving transitions `!hit_g[u] && hit_g[v]`, grouped by transition site.
        let mut action_sources: BTreeMap<u16, Vec<usize>> = BTreeMap::new();
        let mut dialogue_sources: BTreeMap<u16, Vec<usize>> = BTreeMap::new();
        let mut choice_sources: BTreeMap<(u16, String), Vec<usize>> = BTreeMap::new();
        let mut move_sources: BTreeMap<(u16, u16), Vec<usize>> = BTreeMap::new();

        for (u, edges) in graph.edges.iter().enumerate() {
            if hit_g[u] {
                continue;
            }
            for (lbl, v_ref) in edges {
                if !hit_g[*v_ref] {
                    continue;
                }
                match lbl {
                    TransitionLabel::Action { action_id, .. } => {
                        action_sources.entry(*action_id).or_default().push(u);
                    }
                    TransitionLabel::EnterDialogue { node_id, .. } => {
                        dialogue_sources.entry(*node_id).or_default().push(u);
                    }
                    TransitionLabel::ChooseDialogue { node_id, label, .. } => {
                        choice_sources
                            .entry((*node_id, label.clone()))
                            .or_default()
                            .push(u);
                    }
                    TransitionLabel::Move { from, to } => {
                        move_sources.entry((*from, *to)).or_default().push(u);
                    }
                }
            }
        }

        // Skip goals that are achieved purely by location/region arrival or a single unguarded
        // action inside an already-audited guarded region (avoid double-flagging region gates).
        let goal_vars = goal.expr.read_var_mask();
        let has_nontrivial_action_guard = action_sources.keys().any(|&aid| {
            let act = &prog.actions[aid as usize];
            act.requires.iter().any(|c| {
                expr_reads_non_location_var(prog, &c.expr)
                    && !(c.expr.read_var_mask() & !goal_vars).is_empty()
            })
        }) || dialogue_sources.keys().any(|&nid| {
            let node = &prog.nodes[nid as usize];
            node.requires.iter().any(|c| {
                expr_reads_non_location_var(prog, &c.expr)
                    && !(c.expr.read_var_mask() & !goal_vars).is_empty()
            })
        }) || choice_sources.keys().any(|(nid, lbl)| {
            prog.nodes[*nid as usize].instrs.iter().any(|ins| {
                if let DialogueInstr::Choice { options } = ins {
                    options.iter().any(|o| {
                        &o.label == lbl
                            && o.cond.as_ref().is_some_and(|c| {
                                expr_reads_non_location_var(prog, c)
                                    && !(c.read_var_mask() & !goal_vars).is_empty()
                            })
                    })
                } else {
                    false
                }
            })
        });

        // Skip goals that have no non-location, non-goal guards (either unguarded turn-1 actions
        // or actions whose sole bottleneck is an already-audited guarded NavMap region).
        if !has_nontrivial_action_guard {
            continue;
        }

        let mut live_pathways = Vec::new();
        let mut dead_disjuncts = Vec::new();
        let mut seen_live = HashSet::new();

        for (aid, srcs) in &action_sources {
            let act = &prog.actions[*aid as usize];
            if let Some(req) = act.requires_expr() {
                for d in expand_or_disjuncts(&req) {
                    let d_str = render_expr(prog, &d);
                    let uses_nav_d = expr_uses_nav(&d);
                    let live = srcs
                        .iter()
                        .any(|&u| eval_bool_cached(prog, graph, u, &d, uses_nav_d, nav_cache));
                    if live {
                        let label = format!("action:{} via ({d_str})", act.name);
                        if seen_live.insert(label.clone()) {
                            live_pathways.push(label);
                        }
                    } else {
                        dead_disjuncts.push(format!("action:{} via ({d_str})", act.name));
                    }
                }
            } else {
                let label = format!("action:{}", act.name);
                if seen_live.insert(label.clone()) {
                    live_pathways.push(label);
                }
            }
        }

        for (nid, srcs) in &dialogue_sources {
            let node = &prog.nodes[*nid as usize];
            if let Some(req) = node.requires_expr() {
                for d in expand_or_disjuncts(&req) {
                    let d_str = render_expr(prog, &d);
                    let uses_nav_d = expr_uses_nav(&d);
                    let live = srcs
                        .iter()
                        .any(|&u| eval_bool_cached(prog, graph, u, &d, uses_nav_d, nav_cache));
                    if live {
                        let label = format!("dialogue:{} via ({d_str})", node.title);
                        if seen_live.insert(label.clone()) {
                            live_pathways.push(label);
                        }
                    } else {
                        dead_disjuncts.push(format!("dialogue:{} via ({d_str})", node.title));
                    }
                }
            } else {
                let label = format!("dialogue:{}", node.title);
                if seen_live.insert(label.clone()) {
                    live_pathways.push(label);
                }
            }
        }

        for ((nid, choice_lbl), srcs) in &choice_sources {
            let node = &prog.nodes[*nid as usize];
            let cond = node.instrs.iter().find_map(|ins| {
                if let DialogueInstr::Choice { options } = ins {
                    options
                        .iter()
                        .find(|o| &o.label == choice_lbl)
                        .and_then(|o| o.cond.clone())
                } else {
                    None
                }
            });
            if let Some(c) = cond {
                for d in expand_or_disjuncts(&c) {
                    let d_str = render_expr(prog, &d);
                    let uses_nav_d = expr_uses_nav(&d);
                    let live = srcs
                        .iter()
                        .any(|&u| eval_bool_cached(prog, graph, u, &d, uses_nav_d, nav_cache));
                    if live {
                        let label = format!("choice:{}:{choice_lbl} via ({d_str})", node.title);
                        if seen_live.insert(label.clone()) {
                            live_pathways.push(label);
                        }
                    } else {
                        dead_disjuncts
                            .push(format!("choice:{}:{choice_lbl} via ({d_str})", node.title));
                    }
                }
            } else {
                let label = format!("choice:{}:{choice_lbl}", node.title);
                if seen_live.insert(label.clone()) {
                    live_pathways.push(label);
                }
            }
        }

        if live_pathways.is_empty() {
            continue;
        }

        let count = live_pathways.len();
        let below_threshold = count < min_paths;
        let detail = if below_threshold {
            format!(
                "goal `{}` has only {count} reachable unlock pathway(s) (below --min-paths {min_paths})",
                goal.name
            )
        } else {
            format!(
                "goal `{}` has {count} reachable independent unlock pathway(s) (>= {min_paths})",
                goal.name
            )
        };
        audits.push(GateRedundancyAudit {
            gate: format!("goal:{}", goal.name),
            gate_kind: "goal".into(),
            independent_paths: count,
            min_required: min_paths,
            below_threshold,
            live_pathways,
            dead_disjuncts,
            detail,
        });
    }

    audits
}

#[derive(Debug, Clone)]
enum TrackedItem {
    BoolFlag { var_id: u16, var_name: String },
    SetMember {
        var_id: u16,
        var_name: String,
        variant_id: u16,
        variant_name: String,
    },
}

impl TrackedItem {
    fn label(&self) -> String {
        match self {
            TrackedItem::BoolFlag { var_name, .. } => var_name.clone(),
            TrackedItem::SetMember {
                var_name,
                variant_name,
                ..
            } => format!("{var_name}::{variant_name}"),
        }
    }

    fn is_owned(&self, st: &WorldState) -> bool {
        match self {
            TrackedItem::BoolFlag { var_id, .. } => st.vars[*var_id as usize] == Value::Bool(true),
            TrackedItem::SetMember {
                var_id, variant_id, ..
            } => matches!(st.vars[*var_id as usize], Value::Set(bs) if bs.contains(*variant_id as u32)),
        }
    }

    fn mentioned_positively(&self, expr: &IrExpr) -> bool {
        match self {
            TrackedItem::BoolFlag { var_id, .. } => expr_mentions_bool_positively(expr, *var_id, true),
            TrackedItem::SetMember {
                var_id, variant_id, ..
            } => expr_mentions_set_member_positively(expr, *var_id, *variant_id, true),
        }
    }
}

#[derive(Debug, Clone)]
enum ItemConsumerKind {
    NavEdge { from: u16, to: u16 },
    Action { action_id: u16 },
    DialogueEnter { node_id: u16 },
    DialogueChoice { node_id: u16, label: String },
    Goal,
}

fn same_item_consumer(lbl: &TransitionLabel, kind: &ItemConsumerKind) -> bool {
    match (lbl, kind) {
        (TransitionLabel::Move { from, to }, ItemConsumerKind::NavEdge { from: f, to: t }) => {
            from == f && to == t
        }
        (TransitionLabel::Action { action_id, .. }, ItemConsumerKind::Action { action_id: a }) => {
            action_id == a
        }
        (
            TransitionLabel::EnterDialogue { node_id, .. },
            ItemConsumerKind::DialogueEnter { node_id: n },
        ) => node_id == n,
        (
            TransitionLabel::ChooseDialogue { node_id, label, .. },
            ItemConsumerKind::DialogueChoice {
                node_id: n,
                label: l,
            },
        ) => node_id == n && label == l,
        _ => false,
    }
}

pub(super) fn audit_premature_consumptions(
    prog: &CompiledProgram,
    graph: &StateGraph,
    sys_vars: &BTreeSet<u16>,
    goals: &[AuditedGoal],
    goal_hits: &[Vec<bool>],
    goal_can_reach: &[Vec<bool>],
) -> Vec<PrematureConsumptionFinding> {
    let n = graph.states.len();
    let mut items = Vec::new();
    for v in &prog.vars {
        if sys_vars.contains(&v.id) {
            continue;
        }
        match v.ty {
            IrType::Bool => items.push(TrackedItem::BoolFlag {
                var_id: v.id,
                var_name: v.name.clone(),
            }),
            IrType::Set(eid) => {
                for (vid, vname) in prog.enums[eid as usize].variants.iter().enumerate() {
                    items.push(TrackedItem::SetMember {
                        var_id: v.id,
                        var_name: v.name.clone(),
                        variant_id: vid as u16,
                        variant_name: vname.clone(),
                    });
                }
            }
            _ => {}
        }
    }

    type DedupKey = (String, String);
    type BestTrap = (usize, usize, usize, TransitionLabel, Vec<String>);
    let mut best: BTreeMap<DedupKey, BestTrap> = BTreeMap::new();

    for item in &items {
        let mut owned = vec![false; n];
        let mut any_owned = false;
        for (sid, slot) in owned.iter_mut().enumerate().take(n) {
            let own = item.is_owned(&graph.states[sid]);
            *slot = own;
            any_owned |= own;
        }
        if !any_owned {
            continue;
        }

        let has_loss = graph.edges.iter().enumerate().any(|(u, edges)| {
            owned[u] && edges.iter().any(|(_, v)| !owned[*v])
        });
        if !has_loss {
            continue;
        }

        // Build consumer sites guarded positively by `item`.
        let mut consumers: Vec<(String, ItemConsumerKind, Vec<bool>, Vec<bool>)> = Vec::new();
        for edge in &prog.nav_edges {
            if item.mentioned_positively(&edge.guard) {
                let mut hit = vec![false; n];
                for (sid, edges) in graph.edges.iter().enumerate() {
                    if edges.iter().any(|(lbl, _)| {
                        matches!(lbl, TransitionLabel::Move { from, to } if *from == edge.from && *to == edge.to)
                    }) {
                        hit[sid] = true;
                    }
                }
                let ef = backward_ef(graph, &hit);
                consumers.push((
                    format!(
                        "nav:{}->{}",
                        prog.regions[edge.from as usize], prog.regions[edge.to as usize]
                    ),
                    ItemConsumerKind::NavEdge {
                        from: edge.from,
                        to: edge.to,
                    },
                    hit,
                    ef,
                ));
            }
        }
        for act in &prog.actions {
            if act.requires.iter().any(|c| item.mentioned_positively(&c.expr)) {
                let mut hit = vec![false; n];
                for (sid, edges) in graph.edges.iter().enumerate() {
                    if edges.iter().any(|(lbl, _)| {
                        matches!(lbl, TransitionLabel::Action { action_id, .. } if *action_id == act.id)
                    }) {
                        hit[sid] = true;
                    }
                }
                let ef = backward_ef(graph, &hit);
                consumers.push((
                    format!("action:{}", act.name),
                    ItemConsumerKind::Action { action_id: act.id },
                    hit,
                    ef,
                ));
            }
        }
        for node in &prog.nodes {
            if node
                .requires
                .iter()
                .any(|c| item.mentioned_positively(&c.expr))
            {
                let mut hit = vec![false; n];
                for (sid, edges) in graph.edges.iter().enumerate() {
                    if edges.iter().any(|(lbl, _)| {
                        matches!(lbl, TransitionLabel::EnterDialogue { node_id, .. } if *node_id == node.id)
                    }) {
                        hit[sid] = true;
                    }
                }
                let ef = backward_ef(graph, &hit);
                consumers.push((
                    format!("dialogue:{}", node.title),
                    ItemConsumerKind::DialogueEnter { node_id: node.id },
                    hit,
                    ef,
                ));
            }
            let mut seen_ch = BTreeSet::new();
            for instr in &node.instrs {
                if let DialogueInstr::Choice { options } = instr {
                    for opt in options {
                        if opt
                            .cond
                            .as_ref()
                            .is_some_and(|c| item.mentioned_positively(c))
                            && seen_ch.insert(opt.label.clone())
                        {
                            let mut hit = vec![false; n];
                            for (sid, edges) in graph.edges.iter().enumerate() {
                                if edges.iter().any(|(lbl, _)| {
                                    matches!(
                                        lbl,
                                        TransitionLabel::ChooseDialogue { node_id, label, .. }
                                            if *node_id == node.id && label == &opt.label
                                    )
                                }) {
                                    hit[sid] = true;
                                }
                            }
                            let ef = backward_ef(graph, &hit);
                            consumers.push((
                                format!("choice:{}:{}", node.title, opt.label),
                                ItemConsumerKind::DialogueChoice {
                                    node_id: node.id,
                                    label: opt.label.clone(),
                                },
                                hit,
                                ef,
                            ));
                        }
                    }
                }
            }
        }
        for (g_idx, g) in goals.iter().enumerate() {
            if item.mentioned_positively(&g.expr) {
                consumers.push((
                    format!("goal:{}", g.name),
                    ItemConsumerKind::Goal,
                    goal_hits[g_idx].clone(),
                    goal_can_reach[g_idx].clone(),
                ));
            }
        }

        if consumers.is_empty() {
            continue;
        }

        let can_recover = backward_ef(graph, &owned);
        let item_label = item.label();

        for (u, edges) in graph.edges.iter().enumerate() {
            if !owned[u] {
                continue;
            }
            let depth_u = depth_from_root(graph, u);
            for (lbl, v_ref) in edges {
                let v = *v_ref;
                if owned[v] || can_recover[v] {
                    continue;
                }
                let mut lost = Vec::new();
                for (c_label, c_kind, c_hit, c_ef) in &consumers {
                    if same_item_consumer(lbl, c_kind) {
                        continue;
                    }
                    if matches!(c_kind, ItemConsumerKind::Goal) && (c_hit[u] || c_hit[v]) {
                        continue;
                    }
                    if c_ef[u] && !c_ef[v] {
                        lost.push(c_label.clone());
                    }
                }
                if lost.is_empty() {
                    continue;
                }
                lost.sort();
                lost.dedup();
                let lbl_str = prog.format_label(lbl);
                let dk = (item_label.clone(), lbl_str);
                let replace = best
                    .get(&dk)
                    .is_none_or(|prev| (depth_u, u, v) < (prev.0, prev.1, prev.2));
                if replace {
                    best.insert(dk, (depth_u, u, v, lbl.clone(), lost));
                }
            }
        }
    }

    let mut findings = Vec::with_capacity(best.len());
    for ((item_label, lbl_str), (_, u, v, lbl, lost_consumers)) in best {
        let (witness_trace, trace_replayed) = reconstruct_transition_trace(prog, graph, u, v, &lbl);
        let detail = format!(
            "transition `{lbl_str}` prematurely clears `{item_label}`, permanently locking out: {}",
            lost_consumers.join(", ")
        );
        findings.push(PrematureConsumptionFinding {
            item: item_label,
            transition: lbl_str,
            lost_consumers,
            witness_trace,
            trace_replayed,
            detail,
        });
    }
    findings
}
