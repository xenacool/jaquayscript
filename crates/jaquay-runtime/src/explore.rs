//! Exhaustive reachable-state exploration sharing exact `jaquay-ir` operational semantics.

use jaquay_ir::{BitSet256, CompiledProgram, RuntimeError, RuntimeViolation, TransitionLabel, WorldState};
use std::collections::{HashMap, VecDeque};

// ---------------------------------------------------------------------------------------------
// Exhaustive reachable-state exploration (shared semantics with jaquay-checker)
// ---------------------------------------------------------------------------------------------

/// Breadth-first exploration of every reachable `WorldState`, using `jaquay_ir::step_all_enabled`.
pub struct Exploration {
    states: Vec<WorldState>,
    parent: Vec<Option<(usize, TransitionLabel)>>,
    transitions: usize,
    violations: Vec<(usize, TransitionLabel, RuntimeViolation)>,
    truncated: bool,
    max_states: usize,
    nodes_visited: BitSet256,
    index: HashMap<WorldState, usize>,
}

impl Exploration {
    pub fn explore(prog: &CompiledProgram, max_states: usize) -> Self {
        Self::explore_from(prog, prog.initial_state(), max_states)
    }

    pub fn explore_from(prog: &CompiledProgram, start: WorldState, max_states: usize) -> Self {
        let mut ex = Exploration {
            states: vec![start.clone()],
            parent: vec![None],
            transitions: 0,
            violations: Vec::new(),
            truncated: false,
            max_states,
            nodes_visited: start.visited_nodes,
            index: HashMap::new(),
        };
        ex.index.insert(start, 0);
        let full_nav = jaquay_ir::step_preconditions_use_nav(prog);
        let mut coverage = jaquay_ir::StepCoverage {
            nodes_visited: ex.nodes_visited,
            ..Default::default()
        };
        let mut steps_buf = Vec::with_capacity(16);
        let mut queue = VecDeque::from([0usize]);
        while let Some(sid) = queue.pop_front() {
            let cur = ex.states[sid].clone();
            jaquay_ir::step_all_enabled_for_checker(
                prog,
                &cur,
                full_nav,
                &mut coverage,
                &mut steps_buf,
            );
            ex.nodes_visited = coverage.nodes_visited;
            for step in steps_buf.drain(..) {
                if let Some(v) = step.violation {
                    ex.violations.push((sid, step.label, v));
                    continue;
                }
                ex.transitions += 1;
                if ex.index.contains_key(&step.next_state) {
                    continue;
                }
                if ex.states.len() >= max_states {
                    ex.truncated = true;
                    continue;
                }
                let id = ex.states.len();
                ex.index.insert(step.next_state.clone(), id);
                ex.states.push(step.next_state);
                ex.parent.push(Some((sid, step.label)));
                queue.push_back(id);
            }
        }
        ex
    }

    pub fn state_count(&self) -> usize {
        self.states.len()
    }

    pub fn for_each_state(&self, mut f: impl FnMut(usize, &WorldState)) {
        for (sid, st) in self.states.iter().enumerate() {
            f(sid, st);
        }
    }

    pub fn state(&self, idx: usize) -> &WorldState {
        &self.states[idx]
    }

    pub fn world_states(&self) -> Vec<&WorldState> {
        self.states.iter().filter(|s| s.dialogue.is_none()).collect()
    }

    pub fn transitions(&self) -> usize {
        self.transitions
    }

    pub fn violation_count(&self) -> usize {
        self.violations.len()
    }

    pub fn is_truncated(&self) -> bool {
        self.truncated
    }

    pub fn max_states(&self) -> usize {
        self.max_states
    }

    pub fn visited_union(&self) -> BitSet256 {
        self.states
            .iter()
            .fold(self.nodes_visited, |acc, s| acc | s.visited_nodes)
    }

    pub fn index_of(&self, state: &WorldState) -> Option<usize> {
        self.index.get(state).copied()
    }

    /// Shortest transition-label path from the exploration root to state `idx`.
    pub fn labels_to(&self, idx: usize) -> Vec<TransitionLabel> {
        let mut rev = Vec::new();
        let mut cur = idx;
        while let Some((p, lbl)) = &self.parent[cur] {
            rev.push(lbl.clone());
            cur = *p;
        }
        rev.reverse();
        rev
    }

    pub fn trace_to(&self, prog: &CompiledProgram, idx: usize) -> String {
        let labels = self.labels_to(idx);
        if labels.is_empty() {
            return "<initial state>".into();
        }
        labels
            .iter()
            .map(|l| prog.format_label(l))
            .collect::<Vec<_>>()
            .join(" -> ")
    }
}

/// Fail-closed reachability membership: `Ok(true/false)` only when exploration was exhaustive
/// (or the state was found before the cap).
pub fn is_reachable_state(
    prog: &CompiledProgram,
    state: &WorldState,
    max_states: usize,
) -> Result<bool, RuntimeError> {
    let ex = Exploration::explore(prog, max_states);
    if ex.index_of(state).is_some() {
        Ok(true)
    } else if ex.truncated {
        Err(RuntimeError::StateValidation(format!(
            "cannot decide reachability: exploration hit max_states = {max_states}"
        )))
    } else {
        Ok(false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use jaquay_ir::compile_program;
    use jaquay_lang::parse_program;

    #[test]
    fn exploration_accessors_and_truncation_invariants() {
        let ast = parse_program(
            r#"
region Start, End;
state {
    loc: region = Start;
    n: int[0..4] = 0;
}
navmap { edge Start <-> End; }
action Inc() {
    requires n < 4;
    modifies n;
    n = n + 1;
}
"#,
        )
        .unwrap();
        let prog = compile_program(&ast).unwrap();

        let full = Exploration::explore(&prog, 100);
        assert!(!full.is_truncated());
        assert_eq!(full.state_count(), 10);
        assert_eq!(full.violation_count(), 0);
        assert_eq!(full.world_states().len(), 10);
        assert!(full.transitions() > 0);
        let mut counted = 0usize;
        full.for_each_state(|sid, st| {
            assert_eq!(full.state(sid), st);
            assert_eq!(full.index_of(st), Some(sid));
            counted += 1;
        });
        assert_eq!(counted, full.state_count());

        let capped = Exploration::explore(&prog, 3);
        assert!(capped.is_truncated());
        assert_eq!(capped.state_count(), 3);
        assert_eq!(capped.max_states(), 3);
    }
}

