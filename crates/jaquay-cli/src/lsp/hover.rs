//! Multi-facet Markdown hover rendering for compiled JaquayScript declarations and directives.

use super::DocumentState;
use jaquay_checker::Verdict;
use jaquay_codegen::render_expr;
use jaquay_ir::{CompiledProgram, IrChainStage, IrInlineCheckKind, IrReopenTrigger, IrType};
use jaquay_lang::PassiveCheckKind;

fn format_ir_type(prog: &CompiledProgram, ty: &IrType) -> String {
    match ty {
        IrType::Bool => "bool".to_string(),
        IrType::IntRange { lo, hi } => format!("int[{lo}..{hi}]"),
        IrType::Region => "region".to_string(),
        IrType::RegionSet => "set<Region>".to_string(),
        IrType::Enum(eid) => prog.enums[*eid as usize].name.clone(),
        IrType::Set(eid) => format!("set<{}>", prog.enums[*eid as usize].name),
        IrType::Map { key, value } => format!(
            "map<{}, {}>",
            prog.enums[*key as usize].name,
            format_ir_type(prog, value)
        ),
        IrType::List { elem, max_len } => format!("list<{}, {max_len}>", format_ir_type(prog, elem)),
    }
}

fn format_modifies_mask(prog: &CompiledProgram, mask: jaquay_ir::BitSet256) -> String {
    let names: Vec<&str> = prog
        .vars
        .iter()
        .filter(|v| mask.contains(v.id as u32))
        .map(|v| v.name.as_str())
        .collect();
    if names.is_empty() {
        "none".to_string()
    } else {
        names.join(", ")
    }
}

pub(super) fn build_hover_markdown(doc: &DocumentState, word: &str, in_directive: bool) -> Option<String> {
    let mut sections: Vec<String> = Vec::new();
    if let Some(ref prog) = doc.compiled {
        // 1. State variable (+ merged world-phase metadata when declared as `phase`)
        if let Some(var) = prog.vars.iter().find(|v| v.name == word) {
            let ty_s = format_ir_type(prog, &var.ty);
            let init_s = prog.format_value(&var.ty, var.init);
            let mut lines = vec![format!("```jaquay\n{}: {ty_s} = {init_s}\n```", var.name)];
            if let Some(ph) = prog.phases.iter().find(|p| p.var_id == var.id) {
                let mono = if ph.monotonic {
                    "monotonic"
                } else {
                    "non_monotonic"
                };
                let bands: Vec<String> = ph
                    .bands
                    .iter()
                    .map(|b| {
                        if b.lo == b.hi {
                            format!("`{}` ({})", b.label, b.lo)
                        } else {
                            format!("`{}` ({}..={})", b.label, b.lo, b.hi)
                        }
                    })
                    .collect();
                lines.push(format!("World-phase variable (`{mono}`)."));
                if !bands.is_empty() {
                    lines.push(format!("- **bands:** {}", bands.join(", ")));
                }
            } else {
                lines.push("State variable.".to_string());
            }
            sections.push(lines.join("\n"));
        }

        // 1a. Phase band label (e.g. `BloodMoon` in `phase world_phase { Dusk, Night, BloodMoon }`)
        let mut matched_phase_band = false;
        for ph in &prog.phases {
            if let Some(band) = ph.bands.iter().find(|b| b.label == word) {
                matched_phase_band = true;
                let span = if band.lo == band.hi {
                    format!("{}", band.lo)
                } else {
                    format!("{}..={}", band.lo, band.hi)
                };
                let all_bands: Vec<&str> = ph.bands.iter().map(|b| b.label.as_str()).collect();
                sections.push(format!(
                    "**Phase band** `{}::{}` (value `{span}`, bands: `{}`)",
                    ph.var_name,
                    band.label,
                    all_bands.join("`, `")
                ));
            }
        }

        // 1b. Named zero-state-cost state predicate (`tag`)
        if let Some(tag) = prog.tags.iter().find(|t| t.name == word) {
            let mut lines = vec![format!(
                "```jaquay\ntag {} = {}\n```",
                tag.name,
                render_expr(prog, &tag.expr)
            )];
            lines.push("Named zero-state-cost state predicate (`bool`).".to_string());
            let read_vars: Vec<&str> = tag
                .read_vars
                .iter_ones()
                .filter_map(|vid| prog.vars.get(vid as usize).map(|v| v.name.as_str()))
                .collect();
            if !read_vars.is_empty() {
                lines.push(format!("- **reads:** `{}`", read_vars.join("`, `")));
            }
            if let Some(ref sf) = tag.source_file {
                if tag.line > 0 {
                    lines.push(format!("- **defined at:** `{sf}:{}`", tag.line));
                } else {
                    lines.push(format!("- **defined at:** `{sf}`"));
                }
            } else if tag.line > 0 {
                lines.push(format!("- **defined at:** line {}", tag.line));
            }
            let snake = jaquay_codegen::tag_snake_name(&tag.name);
            if tag.snapshot_compatible {
                lines.push(format!(
                    "- **codegen:** `StateSnapshot::is_{snake}()` / `GameRuntime::is_{snake}()`"
                ));
            } else {
                lines.push(format!("- **codegen:** `GameRuntime::is_{snake}()`"));
            }
            sections.push(lines.join("\n"));
        }

        // 1c. Mortal actor entity (`actor Name { ... }`)
        if let Some(actor) = prog.actors.iter().find(|a| a.name == word) {
            let mut lines = vec![format!("```jaquay\nactor {} {{ ... }}\n```", actor.name)];
            if let Some(hrid) = actor.home {
                lines.push(format!("- **home:** `{}`", prog.regions[hrid as usize]));
            }
            lines.push(format!(
                "- **traits:** killable=`{}`, companion=`{}`, stationary=`{}`",
                actor.killable, actor.companion, actor.stationary
            ));
            let mut vars = vec![prog.vars[actor.status_var_id as usize].name.as_str()];
            if let Some(lv) = actor.loc_var_id {
                vars.push(prog.vars[lv as usize].name.as_str());
            }
            if let Some(dv) = actor.disposition_var_id {
                vars.push(prog.vars[dv as usize].name.as_str());
            }
            lines.push(format!("- **backing vars:** `{}`", vars.join("`, `")));
            sections.push(lines.join("\n"));
        }

        // 1d. Cyclic time-of-day clock (`clock Name { ... }`)
        if let Some(clk) = prog.clocks.iter().find(|c| c.name == word) {
            let mut lines = vec![format!(
                "```jaquay\nclock {} {{ days: {}..{}, slots_per_day: {} }}\n```",
                clk.name, clk.min_day, clk.max_day, clk.slots_per_day
            )];
            lines.push(format!(
                "- **initial:** day {}, slot {}",
                clk.init_day, clk.init_slot
            ));
            if let Some(fl) = clk.fatigue_limit {
                lines.push(format!("- **fatigue limit:** `{fl}`"));
            }
            sections.push(lines.join("\n"));
        }

        // 1e. Starting build archetype (`build Name { ... };`)
        if let Some(build) = prog.builds.iter().find(|b| b.name == word) {
            let mut lines = vec![format!("**Build profile** `{}`", build.name)];
            if build.overrides.is_empty() {
                lines.push("- **overrides:** none (uses default initial state)".to_string());
            } else {
                for &(vid, val) in &build.overrides {
                    let v = &prog.vars[vid as usize];
                    lines.push(format!(
                        "- `{}` = `{}`",
                        v.name,
                        prog.format_value(&v.ty, val)
                    ));
                }
            }
            sections.push(lines.join("\n"));
        }

        // 1f. Ordered skill/predicate chain (`chain Name: s1 -> s2 ...;`)
        if let Some(chain) = prog.chains.iter().find(|c| c.name == word) {
            let stages: Vec<String> = chain
                .stages
                .iter()
                .map(|s| match s {
                    IrChainStage::PassiveCheck { label, .. } => label.clone(),
                    IrChainStage::StatePred { expr, .. } => render_expr(prog, expr),
                })
                .collect();
            sections.push(format!(
                "```jaquay\nchain {}: {}\n```\nTemporal skill chain ({} stages; audited by `jaquay builds`).",
                chain.name,
                stages.join(" -> "),
                chain.stages.len()
            ));
        }

        // 1g. Zero-state-cost `<<passive>>` / `<<antipassive>>` voice hooks
        let matching_passives: Vec<_> = prog
            .passive_checks
            .iter()
            .filter(|p| p.name == word)
            .collect();
        if !matching_passives.is_empty() {
            let mut lines = vec![format!(
                "**Passive voice** `{word}` (zero-state-cost, {} hook(s))",
                matching_passives.len()
            )];
            for pc in matching_passives {
                let kw = match pc.kind {
                    PassiveCheckKind::Passive => "passive",
                    PassiveCheckKind::AntiPassive => "antipassive",
                };
                let node_title = prog
                    .nodes
                    .get(pc.node_id as usize)
                    .map(|n| n.title.as_str())
                    .unwrap_or("<node>");
                lines.push(format!(
                    "- `<<{kw} {}>>` in `{node_title}` when `{}`",
                    pc.name,
                    render_expr(prog, &pc.guard)
                ));
            }
            sections.push(lines.join("\n"));
        }

        // 1h. Inline check (`<<white_check>>` / `<<red_check>>` / `<<check>>` with `<<mod>>` / `<<reopen_on>>`)
        if let Some(chk) = prog.inline_checks.iter().find(|c| c.name == word) {
            let kind_kw = match &chk.kind {
                IrInlineCheckKind::Passive => "check",
                IrInlineCheckKind::Red => "red_check",
                IrInlineCheckKind::White { .. } => "white_check",
            };
            let node_title = prog
                .nodes
                .get(chk.node_id as usize)
                .map(|n| n.title.as_str())
                .unwrap_or("<node>");
            let (pnum, pden) = chk.pass_prob.unwrap_or((1, 2));
            let mut lines = vec![format!(
                "**Inline check** `<<{kind_kw} {}>>` in `{node_title}`",
                chk.name
            )];
            lines.push(format!("- **base prob:** `{pnum}/{pden}`"));
            for rule in &chk.prob_rules {
                lines.push(format!(
                    "- **prob_when:** `{}` => `{}/{}`",
                    render_expr(prog, &rule.cond),
                    rule.num,
                    rule.den
                ));
            }
            for m in &chk.modifiers {
                let sign = if m.delta_num >= 0 { "+" } else { "" };
                let lbl = m
                    .label
                    .as_deref()
                    .map(|s| format!(" \"{s}\""))
                    .unwrap_or_default();
                lines.push(format!(
                    "- **mod:** `{sign}{}/{}`{lbl} when `{}`",
                    m.delta_num,
                    m.delta_den,
                    render_expr(prog, &m.cond)
                ));
            }
            if let IrInlineCheckKind::White {
                watermark,
                reopen_triggers,
            } = &chk.kind
            {
                lines.push(format!(
                    "- **watermark:** `{}`",
                    render_expr(prog, watermark)
                ));
                if !reopen_triggers.is_empty() {
                    let trigs: Vec<String> = reopen_triggers
                        .iter()
                        .map(|t| match t {
                            IrReopenTrigger::Bool(e) | IrReopenTrigger::Int(e) => {
                                format!("`{}`", render_expr(prog, e))
                            }
                        })
                        .collect();
                    lines.push(format!("- **reopen_on:** {}", trigs.join(", ")));
                }
            }
            sections.push(lines.join("\n"));
        }

        // 2. Region
        if let Some((rid, region)) = prog.regions.iter().enumerate().find(|(_, r)| r.as_str() == word) {
            let rid = rid as u16;
            let mut lines = vec![format!("**Region** `{region}`")];
            let outgoing: Vec<String> = prog
                .nav_edges
                .iter()
                .filter(|e| e.from == rid)
                .map(|e| {
                    format!(
                        "- `-> {}` when `{}`",
                        prog.regions[e.to as usize],
                        render_expr(prog, &e.guard)
                    )
                })
                .collect();
            if !outgoing.is_empty() {
                lines.push("\nOutgoing NavMap edges:".to_string());
                lines.extend(outgoing);
            }
            let bound_nodes: Vec<&str> = prog
                .nodes
                .iter()
                .filter(|n| n.location == Some(rid))
                .map(|n| n.title.as_str())
                .collect();
            if !bound_nodes.is_empty() {
                lines.push(format!("\nDialogue nodes here: `{}`", bound_nodes.join("`, `")));
            }
            sections.push(lines.join("\n"));
        }

        // 3. Action
        if let Some(act) = prog.actions.iter().find(|a| a.name == word) {
            let kw = if act.is_host { "host action" } else { "action" };
            let params: Vec<String> = act
                .params
                .iter()
                .map(|p| format!("{}: {}", p.name, format_ir_type(prog, &p.ty)))
                .collect();
            let ret = act
                .outcome_enum
                .map(|eid| format!(" -> {}", prog.enums[eid as usize].name))
                .unwrap_or_default();
            let mut lines = vec![format!(
                "```jaquay\n{kw} {}({}){ret}\n```",
                act.name,
                params.join(", ")
            )];
            for req in &act.requires {
                lines.push(format!(
                    "- **requires:** `{}`",
                    jaquay_ir::render_requires_clause(prog, req, &act.params)
                ));
            }
            if let Some(ref ens) = act.ensures {
                lines.push(format!("- **ensures:** `{}`", render_expr(prog, ens)));
            }
            lines.push(format!(
                "- **modifies:** `{}`",
                format_modifies_mask(prog, act.modifies_mask)
            ));
            if let Some(ref rep) = doc.report {
                let prefix = format!("{}::", act.name);
                let dead: Vec<&str> = rep
                    .unreachable_actions
                    .iter()
                    .filter(|s| s.as_str() == act.name || s.starts_with(&prefix))
                    .map(|s| s.as_str())
                    .collect();
                if dead.is_empty() {
                    lines.push("- **reachability:** reachable".to_string());
                } else {
                    lines.push(format!("- **reachability:** unreachable ({})", dead.join(", ")));
                }
            }
            sections.push(lines.join("\n"));
        }

        // 4. Dialogue node
        if let Some(node) = prog.nodes.iter().find(|n| n.title == word) {
            let heading = if node.ambient {
                format!("**Ambient dialogue node** `{}` (zero-state-cost, read-only)", node.title)
            } else {
                format!("**Dialogue node** `{}`", node.title)
            };
            let mut lines = vec![heading];
            if let Some(loc) = node.location {
                lines.push(format!("- **location:** `{}`", prog.regions[loc as usize]));
            }
            for req in &node.requires {
                lines.push(format!(
                    "- **requires:** `{}`",
                    jaquay_ir::render_requires_clause(prog, req, &[])
                ));
            }
            if let Some(ref ens) = node.ensures {
                lines.push(format!("- **ensures:** `{}`", render_expr(prog, ens)));
            }
            if let Some(ref dec) = node.decreases {
                lines.push(format!("- **decreases:** `{}`", render_expr(prog, dec)));
            }
            lines.push(format!(
                "- **modifies:** `{}`",
                format_modifies_mask(prog, node.modifies_mask)
            ));
            if let Some(ref rep) = doc.report {
                let dead = rep.unreachable_nodes.iter().any(|n| n == &node.title);
                lines.push(format!(
                    "- **reachability:** {}",
                    if dead { "unreachable" } else { "reachable" }
                ));
            }
            sections.push(lines.join("\n"));
        }

        // 5. Enum or Enum variant (skip synthetic phase enum variant if already shown as phase band)
        if let Some(en) = prog.enums.iter().find(|e| e.name == word) {
            sections.push(format!(
                "```jaquay\nenum {} {{ {} }}\n```",
                en.name,
                en.variants.join(", ")
            ));
        }
        if !matched_phase_band {
            for en in &prog.enums {
                if en.variants.iter().any(|v| v == word) {
                    sections.push(format!(
                        "**Enum variant** `{}::{word}` (values: `{}`)",
                        en.name,
                        en.variants.join("`, `")
                    ));
                }
            }
        }

        // 6. Property (with live verification verdict!)
        if let Some(ref rep) = doc.report
            && let Some(prop) = rep
                .runtime_errors
                .iter()
                .chain(rep.properties.iter())
                .find(|p| p.name == word)
        {
            let verdict = match prop.verdict {
                Verdict::Pass => "PASS",
                Verdict::Fail => "FAIL",
                Verdict::BoundedUnknown => "BOUNDED/UNKNOWN",
                Verdict::UnsupportedInSlice => "UNSUPPORTED/SLICE",
                Verdict::UnsupportedInSymbolic => "UNSUPPORTED/SYMBOLIC",
            };
            let mut lines = vec![
                format!("**Property** `{}` (`{}`)", prop.name, prop.kind),
                format!("- **verdict:** `{verdict}`"),
                format!("- **detail:** {}", prop.detail),
                format!(
                    "- **state space:** {} states, {} transitions (truncated: {})",
                    rep.states_explored, rep.transitions_explored, rep.truncated
                ),
            ];
            if !prop.trace.is_empty() {
                lines.push(format!(
                    "- **trace:** {} step(s), kernel replay verified: {}",
                    prop.trace.len(),
                    prop.trace_replayed
                ));
            }
            sections.push(lines.join("\n"));
        }
    }

    if !sections.is_empty() {
        return Some(sections.join("\n\n---\n\n"));
    }

    // Inline Yarn directive keyword hover when cursor is inside `<<...>>`.
    if in_directive
        && let Some(doc_str) = directive_keyword_doc(word)
    {
        return Some(doc_str.to_string());
    }

    // Fallback to source index if the file has a syntax/compile error
    doc.index
        .lookup(word)
        .map(|d| format!("**{}** `{}`\n\n`{}`", d.kind.label(), d.name, d.detail))
}

fn directive_keyword_doc(word: &str) -> Option<&'static str> {
    match word {
        "passive" => Some(
            "**Directive** `<<passive Name when cond>> ... <<endpassive>>`\n\nZero-state-cost read-only voice interjection audited by `jaquay builds`.",
        ),
        "antipassive" => Some(
            "**Directive** `<<antipassive Name when cond>> ... <<endantipassive>>`\n\nZero-state-cost low-skill failure-voice hook audited by `jaquay builds`.",
        ),
        "mod" => Some(
            "**Directive** `<<mod +/-p/q \"Label\" when cond>>`\n\nAdditive exact-rational probability modifier on `<<white_check>>` / `<<red_check>>` (clamped to `[0, 1]`).",
        ),
        "prob_when" => Some(
            "**Directive** `<<prob_when cond => p/q>>`\n\nOrdered conditional base probability override before additive `<<mod>>` deltas.",
        ),
        "reopen_on" => Some(
            "**Directive** `<<reopen_on expr>>`\n\nMonotone trigger that reopens a failed `<<white_check>>` (bool `false -> true` or int strictly increasing).",
        ),
        "reopen_on_mods" => Some(
            "**Flag** `reopen_on_mods`\n\nAutomatically reopens a failed `<<white_check>>` whenever any positive `<<mod>>` guard becomes newly satisfied.",
        ),
        _ => None,
    }
}
