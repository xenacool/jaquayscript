//! `jaquay sim`: interactive / scriptable terminal simulator over the exact verified
//! `jaquay-ir` transition semantics (the same semantics the checker and generated runtimes use).

use jaquay_checker::{CheckConfig, PropertyReport, TraceStep, Verdict, check_program};
use jaquay_codegen::{render_expr, runtime_core};
use jaquay_ir::{CompiledProgram, IrType, StepOutput, TransitionLabel, Value, WorldState, step_all_enabled};
use jaquay_kernel::v1;
use std::io::Write;
use std::process::ExitCode;

pub enum Flow {
    Continue,
    Quit,
}

pub struct Sim<'a> {
    prog: &'a CompiledProgram,
    state: WorldState,
    history: Vec<WorldState>,
    last_events: Vec<String>,
    out: &'a mut dyn Write,
}

const HELP: &str = "\
Commands:
  look | l | state            Show location, state, dialogue, exits, and everything you can do
  edges [all]                 Open NavMap edges from here (or across the whole map)
  go <Region>                 Walk along an open NavMap edge (alias: move)
  do <Action> [Outcome]       Perform a world/host action (alias: perform; also Action::Outcome)
  talk <Node>                 Start a dialogue node bound to the current region
  choose <n | label prefix>   Pick a Yarn option in the active dialogue
  options | ls                Number every enabled transition
  step <n>                    Take enabled transition #n (from `options`)
  undo | reset                Undo the last step / restart from the initial state
  save [file] | load <file>   Write/read a fail-closed SaveState (prints JSON if no file)
  expect <lhs>=<rhs>          Assert: <var>=<value>, region=<R>, dialogue=<Node|none>,
                              event=<Name> (emitted by the last step), choices=<count>
  expect-fail <command>       Assert that <command> is rejected (e.g. `expect-fail go Vault`)
  help | quit";

fn eq_ci(a: &str, b: &str) -> bool {
    a.eq_ignore_ascii_case(b)
}

impl<'a> Sim<'a> {
    pub fn new(prog: &'a CompiledProgram, out: &'a mut dyn Write) -> Self {
        Self {
            prog,
            state: prog.initial_state(),
            history: Vec::new(),
            last_events: Vec::new(),
            out,
        }
    }

    fn say(&mut self, s: impl AsRef<str>) {
        let _ = writeln!(self.out, "{}", s.as_ref());
    }

    pub fn write_raw(&mut self, s: &str) {
        let _ = self.out.write_all(s.as_bytes());
    }

    pub fn flush(&mut self) {
        let _ = self.out.flush();
    }

    pub fn region_name(&self) -> String {
        jaquay_ir::current_region(self.prog, &self.state)
            .map(|r| self.prog.regions[r as usize].clone())
            .unwrap_or_else(|| "-".into())
    }

    pub fn prompt(&self) -> String {
        match &self.state.dialogue {
            Some(d) => format!("jaquay[{}:{}]> ", self.region_name(), self.prog.nodes[d.node_id as usize].title),
            None => format!("jaquay[{}]> ", self.region_name()),
        }
    }

    fn enabled(&self) -> Vec<StepOutput> {
        step_all_enabled(self.prog, &self.state)
    }

    fn apply(&mut self, step: StepOutput) -> Result<(), String> {
        if let Some(v) = &step.violation {
            return Err(format!(
                "contract violation on {}: {v:?} (state unchanged)",
                self.prog.format_label(&step.label)
            ));
        }
        let was_in_dialogue = self.state.dialogue.is_some();
        self.say(format!("→ {}", self.prog.format_label(&step.label)));
        for line in &step.dialogue_lines {
            let mut s = match &line.speaker {
                Some(sp) => format!("  {sp}: {}", line.text),
                None => format!("  {}", line.text),
            };
            for t in &line.tags {
                s.push_str(&format!(" #{t}"));
            }
            if let Some(id) = &line.line_id {
                s.push_str(&format!(" #line:{id}"));
            }
            self.say(s);
        }
        if !step.emitted_effects.is_empty() {
            for eff in &step.emitted_effects {
                self.say(format!("  ⚑ event: {eff}"));
            }
        } else {
            for ev in &step.emitted_events {
                self.say(format!("  ⚑ event: {ev}"));
            }
        }
        self.history.push(std::mem::replace(&mut self.state, step.next_state));
        self.last_events = step.emitted_events;
        if self.state.dialogue.is_some() {
            self.print_choices();
        } else if was_in_dialogue {
            self.say("  (dialogue ended)");
        }
        if matches!(step.label, TransitionLabel::Move { .. }) {
            let exits = self.open_exits().join(", ");
            self.say(format!("  You are in {}. Open exits: {}", self.region_name(), if exits.is_empty() { "none".into() } else { exits }));
        }
        Ok(())
    }

    fn open_exits(&self) -> Vec<String> {
        self.enabled()
            .iter()
            .filter_map(|s| match s.label {
                TransitionLabel::Move { to, .. } => Some(self.prog.regions[to as usize].clone()),
                _ => None,
            })
            .collect()
    }

    fn choices(&self) -> Vec<(u16, String)> {
        self.enabled()
            .into_iter()
            .filter_map(|s| match s.label {
                TransitionLabel::ChooseDialogue { choice_idx, label, .. } => Some((choice_idx, label)),
                _ => None,
            })
            .collect()
    }

    fn print_choices(&mut self) {
        let choices = self.choices();
        if choices.is_empty() {
            self.say("  (no options available)");
        }
        for (idx, label) in choices {
            self.say(format!("  [{idx}] {label}"));
        }
    }

    fn look(&mut self) {
        let prog = self.prog;
        self.say(format!("== Region: {} ==", self.region_name()));
        self.say(format!("State: {}", prog.format_state(&self.state)));
        match &self.state.dialogue {
            Some(d) => {
                let depth = v1::detour_depth(d.detour_stack);
                self.say(format!(
                    "Dialogue: {} (entered via {}, detour depth {depth})",
                    prog.nodes[d.node_id as usize].title, prog.nodes[d.entry_node as usize].title
                ));
                self.say("Choices:");
                self.print_choices();
                return;
            }
            None => self.say("Dialogue: none"),
        }
        let exits = self.open_exits();
        self.say(format!("Open exits: {}", if exits.is_empty() { "none".into() } else { exits.join(", ") }));
        if let Some(cur) = jaquay_ir::current_region(prog, &self.state) {
            let ctx = jaquay_ir::EvalCtx::new(prog, &self.state);
            let blocked: Vec<String> = prog
                .nav_edges
                .iter()
                .filter(|e| e.from == cur && !jaquay_ir::eval_bool(&e.guard, ctx).unwrap_or(false))
                .map(|e| format!("{} (needs: {})", prog.regions[e.to as usize], render_expr(prog, &e.guard)))
                .collect();
            if !blocked.is_empty() {
                self.say(format!("Blocked exits: {}", blocked.join("; ")));
            }
        }
        let mut actions = Vec::new();
        let mut talks = Vec::new();
        for s in self.enabled() {
            match &s.label {
                TransitionLabel::Action { .. } => actions.push(prog.format_label(&s.label)),
                TransitionLabel::EnterDialogue { node_id, .. } => talks.push(prog.nodes[*node_id as usize].title.clone()),
                _ => {}
            }
        }
        self.say(format!("Actions: {}", if actions.is_empty() { "none".into() } else { actions.join(", ") }));
        self.say(format!("Talk: {}", if talks.is_empty() { "none".into() } else { talks.join(", ") }));
    }

    fn edges(&mut self, all: bool) {
        let prog = self.prog;
        let adj = match jaquay_ir::open_nav_adjacency(prog, &self.state) {
            Ok(a) => a,
            Err(v) => {
                self.say(format!("navmap guard evaluation failed: {v:?}"));
                return;
            }
        };
        let cur = jaquay_ir::current_region(prog, &self.state);
        let mut lines = Vec::new();
        for (from, open_set) in adj.iter().enumerate().take(prog.regions.len()) {
            if !all && cur != Some(from as u16) {
                continue;
            }
            for to in 0..prog.regions.len() {
                if from != to && open_set.contains(to as u32) {
                    lines.push(format!("  {} -> {}", prog.regions[from], prog.regions[to]));
                }
            }
        }
        self.say(format!("Open edges ({}):", lines.len()));
        for l in lines {
            self.say(l);
        }
    }

    fn take(&mut self, pick: impl Fn(&TransitionLabel) -> bool, not_found: String) -> Result<(), String> {
        let step = self
            .enabled()
            .into_iter()
            .find(|s| pick(&s.label))
            .ok_or(not_found)?;
        self.apply(step)
    }

    fn go(&mut self, arg: &str) -> Result<(), String> {
        let prog = self.prog;
        let to = prog
            .regions
            .iter()
            .position(|r| eq_ci(r, arg))
            .ok_or_else(|| format!("unknown region '{arg}' (regions: {})", prog.regions.join(", ")))? as u16;
        if self.state.dialogue.is_some() {
            return Err("cannot walk while in dialogue; choose an option first".into());
        }
        let here = self.region_name();
        let reason = prog
            .nav_edges
            .iter()
            .find(|e| Some(e.from) == jaquay_ir::current_region(prog, &self.state) && e.to == to)
            .map(|e| format!("edge {here} -> {} is closed (needs: {})", prog.regions[to as usize], render_expr(prog, &e.guard)))
            .unwrap_or_else(|| format!("no NavMap edge {here} -> {}", prog.regions[to as usize]));
        self.take(|l| matches!(l, TransitionLabel::Move { to: t, .. } if *t == to), reason)
    }

    fn act(&mut self, args: &[&str]) -> Result<(), String> {
        let prog = self.prog;
        // Accept `do PullLever A Win`, `do PullLever(A)::Win`, `do FightGuard::Win`, ...
        let normalized = args.join(" ").replace("::", " ").replace(['(', ')', ','], " ");
        let toks: Vec<&str> = normalized.split_whitespace().collect();
        let Some((name, rest)) = toks.split_first() else {
            return Err("usage: do <Action> [args...] [Outcome]".into());
        };
        let act = prog
            .actions
            .iter()
            .find(|a| eq_ci(&a.name, name))
            .ok_or_else(|| {
                let names: Vec<&str> = prog.actions.iter().map(|a| a.name.as_str()).collect();
                format!("unknown action '{name}' (actions: {})", names.join(", "))
            })?;
        let candidates: Vec<StepOutput> = self
            .enabled()
            .into_iter()
            .filter(|s| matches!(&s.label, TransitionLabel::Action { action_id, .. } if *action_id == act.id))
            .collect();
        if candidates.is_empty() {
            let why = if self.state.dialogue.is_some() {
                "the player is in dialogue".to_string()
            } else if act.params.is_empty() {
                jaquay_ir::explain_blocked_action(prog, &self.state, act.id, &[])
                    .map(|r| r.to_string())
                    .unwrap_or_else(|| "no enabled branch".to_string())
            } else if !act.requires.is_empty() {
                let rendered: Vec<String> = act
                    .requires
                    .iter()
                    .map(|c| jaquay_ir::render_requires_clause(prog, c, &act.params))
                    .collect();
                format!("requires: {}", rendered.join("; "))
            } else {
                "no enabled branch".to_string()
            };
            return Err(format!("action {} is not enabled ({why})", act.name));
        }
        // Token views of each candidate: args ++ [branch] ++ picks (and the branch-less variant).
        let views = |s: &StepOutput| -> (Vec<String>, Vec<String>) {
            let TransitionLabel::Action { branch, args, picks, .. } = &s.label else {
                return (Vec::new(), Vec::new());
            };
            let arg_s: Vec<String> = args
                .iter()
                .zip(&act.params)
                .map(|(v, p)| prog.format_value(&p.ty, *v))
                .collect();
            let pick_s: Vec<String> = picks
                .iter()
                .map(|(eid, vid)| prog.format_value(&IrType::Enum(*eid), Value::Enum(*vid)))
                .collect();
            let mut full = arg_s.clone();
            full.extend(branch.clone());
            full.extend(pick_s.iter().cloned());
            let mut alt = arg_s;
            alt.extend(pick_s);
            (full, alt)
        };
        let toks_match = |a: &[String], b: &[&str]| a.len() == b.len() && a.iter().zip(b).all(|(x, y)| eq_ci(x, y));
        let mut exact = Vec::new();
        let mut loose = Vec::new();
        for c in candidates {
            let (full, alt) = views(&c);
            if toks_match(&full, rest) {
                exact.push(c);
            } else if (full.len() >= rest.len() && toks_match(&full[..rest.len()], rest)) || toks_match(&alt, rest) {
                loose.push(c);
            }
        }
        let pool = if exact.is_empty() { loose } else { exact };
        match pool.len() {
            1 => self.apply(pool.into_iter().next().unwrap()),
            0 => Err(format!(
                "action {} has no enabled variant matching `{}`",
                act.name,
                rest.join(" ")
            )),
            _ => {
                let opts: Vec<String> = pool.iter().map(|s| prog.format_label(&s.label)).collect();
                Err(format!(
                    "action {} has several possible outcomes; specify one of: {}",
                    act.name,
                    opts.join(", ")
                ))
            }
        }
    }

    fn talk(&mut self, arg: &str) -> Result<(), String> {
        let prog = self.prog;
        let node = prog
            .nodes
            .iter()
            .find(|n| eq_ci(&n.title, arg))
            .ok_or_else(|| format!("unknown dialogue node '{arg}'"))?;
        let why = match jaquay_ir::explain_blocked_dialogue(prog, &self.state, node.id) {
            Some(jaquay_ir::BlockReason::InDialogue { .. }) => "already in dialogue".to_string(),
            Some(jaquay_ir::BlockReason::WrongLocation {
                required_region_name,
                ..
            }) => format!("{} is located in {required_region_name}", node.title),
            Some(reason) => reason.to_string(),
            None => "not enabled".to_string(),
        };
        let id = node.id;
        self.take(
            |l| matches!(l, TransitionLabel::EnterDialogue { node_id, .. } if *node_id == id),
            format!("cannot talk to {}: {why}", node.title),
        )
    }

    fn choose(&mut self, arg: &str) -> Result<(), String> {
        if self.state.dialogue.is_none() {
            return Err("not in dialogue".into());
        }
        let choices = self.choices();
        let idx = match arg.parse::<u16>() {
            Ok(n) => n,
            Err(_) => {
                let lower = arg.to_ascii_lowercase();
                let matches: Vec<&(u16, String)> = choices
                    .iter()
                    .filter(|(_, l)| l.to_ascii_lowercase().starts_with(&lower))
                    .collect();
                match matches.as_slice() {
                    [one] => one.0,
                    [] => return Err(format!("no available option starts with '{arg}'")),
                    _ => return Err(format!("option prefix '{arg}' is ambiguous")),
                }
            }
        };
        let listing: Vec<String> = choices.iter().map(|(i, l)| format!("[{i}] {l}")).collect();
        self.take(
            |l| matches!(l, TransitionLabel::ChooseDialogue { choice_idx, .. } if *choice_idx == idx),
            format!("option #{idx} is not available (available: {})", listing.join(", ")),
        )
    }

    fn options(&mut self) {
        let labels: Vec<String> = self.enabled().iter().map(|s| {
            let mut l = self.prog.format_label(&s.label);
            if let Some(v) = &s.violation {
                l.push_str(&format!("  !! violates contract: {v:?}"));
            }
            l
        }).collect();
        self.say(format!("Enabled transitions ({}):", labels.len()));
        for (i, l) in labels.iter().enumerate() {
            self.say(format!("  {i:2}. {l}"));
        }
    }

    fn expect(&mut self, arg: &str) -> Result<(), String> {
        let (lhs, rhs) = arg
            .split_once('=')
            .map(|(a, b)| (a.trim(), b.trim()))
            .ok_or("usage: expect <lhs>=<rhs>")?;
        let prog = self.prog;
        let actual = match lhs {
            "region" => self.region_name(),
            "dialogue" => self
                .state
                .dialogue
                .as_ref()
                .map(|d| prog.nodes[d.node_id as usize].title.clone())
                .unwrap_or_else(|| "none".into()),
            "choices" => self.choices().len().to_string(),
            "event" => {
                return if self.last_events.iter().any(|e| eq_ci(e, rhs)) {
                    self.say(format!("  ✓ event {rhs} was emitted"));
                    Ok(())
                } else {
                    Err(format!("expected event {rhs}, last step emitted [{}]", self.last_events.join(", ")))
                };
            }
            var => {
                let (i, v) = prog
                    .vars
                    .iter()
                    .enumerate()
                    .find(|(_, v)| v.name == var)
                    .ok_or_else(|| format!("unknown expectation target '{var}'"))?;
                prog.format_value(&v.ty, self.state.vars[i])
            }
        };
        let norm = |s: &str| s.replace(' ', "").to_ascii_lowercase();
        if norm(&actual) == norm(rhs) {
            self.say(format!("  ✓ {lhs} = {actual}"));
            Ok(())
        } else {
            Err(format!("expected {lhs} = {rhs}, found {actual}"))
        }
    }

    /// Executes one command line.
    pub fn exec(&mut self, line: &str) -> Result<Flow, String> {
        let parts: Vec<&str> = line.split_whitespace().collect();
        let Some((&cmd, args)) = parts.split_first() else {
            return Ok(Flow::Continue);
        };
        match (cmd.to_ascii_lowercase().as_str(), args) {
            ("help" | "?", _) => self.say(HELP),
            ("quit" | "exit" | "q", _) => return Ok(Flow::Quit),
            ("look" | "l" | "state", _) => self.look(),
            ("edges", []) => self.edges(false),
            ("edges", ["all"]) => self.edges(true),
            ("go" | "move", [r]) => self.go(r)?,
            ("do" | "perform", a) if !a.is_empty() => self.act(a)?,
            ("talk", [n]) => self.talk(n)?,
            ("choose" | "c", a) if !a.is_empty() => self.choose(&a.join(" "))?,
            ("options" | "ls" | "enabled", _) => self.options(),
            ("step", [n]) => {
                let i: usize = n.parse().map_err(|_| format!("step expects an index, got '{n}'"))?;
                let step = self
                    .enabled()
                    .into_iter()
                    .nth(i)
                    .ok_or_else(|| format!("no enabled transition #{i}"))?;
                self.apply(step)?;
            }
            ("undo", []) => {
                let prev = self.history.pop().ok_or("nothing to undo")?;
                self.state = prev;
                self.last_events.clear();
                self.say(format!("↶ undone. {}", self.prog.format_state(&self.state)));
            }
            ("reset", []) => {
                self.history.push(std::mem::replace(&mut self.state, self.prog.initial_state()));
                self.last_events.clear();
                self.say("↺ reset to the initial state");
            }
            ("save", []) => {
                let json = runtime_core::save_state_json(self.prog, &self.state);
                self.say(json);
            }
            ("save", [path]) => {
                let json = runtime_core::save_state_json(self.prog, &self.state);
                std::fs::write(path, json).map_err(|e| format!("failed to write '{path}': {e}"))?;
                self.say(format!("saved to {path}"));
            }
            ("load", [path]) => {
                let json = std::fs::read_to_string(path).map_err(|e| format!("failed to read '{path}': {e}"))?;
                let st = runtime_core::load_state_json(self.prog, &json).map_err(|e| format!("load rejected: {e}"))?;
                self.history.push(std::mem::replace(&mut self.state, st));
                self.last_events.clear();
                self.say(format!("loaded {path}: {}", self.prog.format_state(&self.state)));
            }
            ("expect", a) if !a.is_empty() => self.expect(&a.join(" "))?,
            ("expect-fail", a) if !a.is_empty() => {
                let snapshot = (self.state.clone(), self.history.len(), self.last_events.clone());
                match self.exec(&a.join(" ")) {
                    Err(e) => self.say(format!("  ✓ rejected as expected: {e}")),
                    Ok(_) => {
                        self.state = snapshot.0;
                        self.history.truncate(snapshot.1);
                        self.last_events = snapshot.2;
                        return Err(format!("expected `{}` to be rejected, but it succeeded", a.join(" ")));
                    }
                }
            }
            _ => return Err(format!("unrecognized command '{line}' (type `help`)")),
        }
        Ok(Flow::Continue)
    }
}

/// Splits a `--script` string into commands (`;` or newline separated, `#` comments).
pub fn split_script(script: &str) -> Vec<String> {
    script
        .split([';', '\n'])
        .map(|c| c.trim())
        .filter(|c| !c.is_empty() && !c.starts_with('#'))
        .map(String::from)
        .collect()
}

fn format_dialogue_cursor(prog: &CompiledProgram, state: &WorldState) -> String {
    match &state.dialogue {
        Some(d) => format!("{}@pc{}", prog.nodes[d.node_id as usize].title, d.pc),
        None => "none".to_string(),
    }
}

fn compute_state_diff(prog: &CompiledProgram, prev: &WorldState, next: &WorldState) -> Vec<String> {
    let mut diffs = Vec::new();
    for (i, v) in prog.vars.iter().enumerate() {
        if prev.vars[i] != next.vars[i] {
            diffs.push(format!(
                "{}: {} -> {}",
                v.name,
                prog.format_value(&v.ty, prev.vars[i]),
                prog.format_value(&v.ty, next.vars[i])
            ));
        }
    }
    let prev_dlg = format_dialogue_cursor(prog, prev);
    let next_dlg = format_dialogue_cursor(prog, next);
    if prev_dlg != next_dlg {
        diffs.push(format!("dialogue: {prev_dlg} -> {next_dlg}"));
    }
    for (i, n) in prog.nodes.iter().enumerate() {
        if n.counts_visits {
            let old_c = prev.visit_counts.get(i).copied().unwrap_or(0);
            let new_c = next.visit_counts.get(i).copied().unwrap_or(0);
            if old_c != new_c {
                diffs.push(format!("visit_count({}): {old_c} -> {new_c}", n.title));
            }
        }
    }
    diffs
}

fn pick_replay_step(
    prog: &CompiledProgram,
    state: &WorldState,
    expected: &TraceStep,
) -> Option<StepOutput> {
    let mut matches: Vec<StepOutput> = step_all_enabled(prog, state)
        .into_iter()
        .filter(|s| prog.format_label(&s.label) == expected.action)
        .collect();
    if matches.len() <= 1 {
        return matches.pop();
    }
    if let Some(pos) = matches
        .iter()
        .position(|s| prog.format_state(&s.next_state) == expected.state_summary)
    {
        return Some(matches.swap_remove(pos));
    }
    matches.into_iter().next()
}

fn render_replayed_step(
    prog: &CompiledProgram,
    state: &mut WorldState,
    heading: &str,
    step_spec: &TraceStep,
    out: &mut dyn Write,
) -> Result<(), String> {
    let Some(step) = pick_replay_step(prog, state, step_spec) else {
        return Err(format!(
            "cannot replay `{}` from state ({})",
            step_spec.action,
            prog.format_state(state)
        ));
    };

    let _ = writeln!(out, "{heading}: {}", prog.format_label(&step.label));
    for line in &step.dialogue_lines {
        let mut s = match &line.speaker {
            Some(sp) => format!("  {sp}: {}", line.text),
            None => format!("  {}", line.text),
        };
        for t in &line.tags {
            s.push_str(&format!(" #{t}"));
        }
        if let Some(id) = &line.line_id {
            s.push_str(&format!(" #line:{id}"));
        }
        let _ = writeln!(out, "{s}");
    }
    for ev in &step.emitted_events {
        let _ = writeln!(out, "  ⚑ event: {ev}");
    }

    let prev = state.clone();
    if let Some(v) = &step.violation {
        let _ = writeln!(out, "  !! runtime violation: {v:?}");
        return Ok(());
    }

    let was_in_dialogue = prev.dialogue.is_some();
    *state = step.next_state;

    let diffs = compute_state_diff(prog, &prev, state);
    if diffs.is_empty() {
        let _ = writeln!(out, "  (no state change)");
    } else {
        for d in diffs {
            let _ = writeln!(out, "  Δ {d}");
        }
    }

    if state.dialogue.is_some() {
        let choices: Vec<(u16, String)> = step_all_enabled(prog, state)
            .into_iter()
            .filter_map(|s| match s.label {
                TransitionLabel::ChooseDialogue { choice_idx, label, .. } => {
                    Some((choice_idx, label))
                }
                _ => None,
            })
            .collect();
        if !choices.is_empty() {
            let _ = writeln!(out, "  Available choices:");
            for (idx, label) in choices {
                let _ = writeln!(out, "    [{idx}] {label}");
            }
        }
    } else if was_in_dialogue {
        let _ = writeln!(out, "  (dialogue ended)");
    }

    Ok(())
}

fn find_property<'a>(
    properties: &'a [PropertyReport],
    runtime_errors: &'a [PropertyReport],
    name: &str,
) -> Option<&'a PropertyReport> {
    let all = properties.iter().chain(runtime_errors.iter());
    if let Some(exact) = all.clone().find(|p| p.name == name) {
        return Some(exact);
    }
    let ci: Vec<&PropertyReport> = all.filter(|p| p.name.eq_ignore_ascii_case(name)).collect();
    if ci.len() == 1 {
        Some(ci[0])
    } else {
        None
    }
}

/// Runs `jaquay-checker`, extracts the counterexample trace for `property_name`, and replays every
/// step through the simulator rendering full Yarn dialogue lines, emitted events, and state diffs.
pub fn replay_failure(
    prog: &CompiledProgram,
    path: &str,
    property_name: &str,
    max_states: usize,
    out: &mut dyn Write,
) -> ExitCode {
    let report = check_program(prog, CheckConfig { max_states });
    let Some(prop) = find_property(&report.properties, &report.runtime_errors, property_name) else {
        let available: Vec<&str> = report
            .properties
            .iter()
            .chain(report.runtime_errors.iter())
            .map(|p| p.name.as_str())
            .collect();
        eprintln!(
            "error: property '{property_name}' not found in '{path}' (available: {})",
            if available.is_empty() {
                "none".to_string()
            } else {
                available.join(", ")
            }
        );
        return ExitCode::from(2);
    };

    match prop.verdict {
        Verdict::Pass => {
            eprintln!(
                "error: property '{}' ({}) PASSED — no failure counterexample to replay",
                prop.name, prop.kind
            );
            return ExitCode::from(1);
        }
        Verdict::BoundedUnknown => {
            eprintln!(
                "error: property '{}' ({}) is BOUNDED/UNKNOWN (max_states={}) — no counterexample to replay",
                prop.name, prop.kind, report.max_states
            );
            return ExitCode::from(1);
        }
        Verdict::UnsupportedInSlice | Verdict::UnsupportedInSymbolic => {
            eprintln!(
                "error: property '{}' ({}) is {:?} — no counterexample to replay",
                prop.name, prop.kind, prop.verdict
            );
            return ExitCode::from(1);
        }
        Verdict::Fail => {}
    }

    let _ = writeln!(out, "=== Counterexample Replay: {} ({}) ===", prop.name, prop.kind);
    let _ = writeln!(out, "File: {path}");
    let _ = writeln!(out, "Detail: {}", prop.detail);
    let _ = writeln!(out, "Kernel replay verified: {}", prop.trace_replayed);
    let _ = writeln!(out);

    let mut state = prog.initial_state();
    let mut step_count = 0usize;

    let mut trace_iter = prop.trace.iter();
    if let Some(first) = trace_iter.next() {
        if first.action == "<init>" {
            let _ = writeln!(out, "Step 0: <init>");
            let _ = writeln!(out, "  State: {}", prog.format_state(&state));
        } else {
            let _ = writeln!(out, "Step 0: <init>");
            let _ = writeln!(out, "  State: {}", prog.format_state(&state));
            let _ = writeln!(out);
            step_count += 1;
            if let Err(e) = render_replayed_step(prog, &mut state, &format!("Step {step_count}"), first, out) {
                eprintln!("error: counterexample replay failed at step {step_count}: {e}");
                return ExitCode::from(1);
            }
        }
    } else {
        let _ = writeln!(out, "Step 0: <init>");
        let _ = writeln!(out, "  State: {}", prog.format_state(&state));
    }

    for step_spec in trace_iter {
        let _ = writeln!(out);
        step_count += 1;
        if let Err(e) = render_replayed_step(prog, &mut state, &format!("Step {step_count}"), step_spec, out) {
            eprintln!("error: counterexample replay failed at step {step_count}: {e}");
            return ExitCode::from(1);
        }
    }

    if !prop.cycle.is_empty() {
        let _ = writeln!(out);
        let _ = writeln!(out, "--- Fair Counterexample Cycle (loops infinitely) ---");
        for (idx, step_spec) in prop.cycle.iter().enumerate() {
            let _ = writeln!(out);
            if let Err(e) = render_replayed_step(
                prog,
                &mut state,
                &format!("Cycle Step ↻{idx}"),
                step_spec,
                out,
            ) {
                eprintln!("error: counterexample cycle replay failed at step ↻{idx}: {e}");
                return ExitCode::from(1);
            }
        }
    }

    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "=== End of Counterexample ({step_count} step(s){}) ===",
        if prop.cycle.is_empty() {
            String::new()
        } else {
            format!(", {} cycle step(s)", prop.cycle.len())
        }
    );
    let _ = writeln!(out, "Final state: {}", prog.format_state(&state));
    let _ = writeln!(out, "Failure: {}", prop.detail);

    ExitCode::SUCCESS
}
