//! Line-by-line interactive dialogue presenter wrapping `CompiledProgram` + `WorldState`.
//!
//! Strictly delegates all operational semantics to `jaquay-ir` (`step_all_enabled`,
//! `explain_blocked_dialogue`, `explain_blocked_action`) and `jaquay_runtime::save`
//! (`save_state_json` / `load_state_json`), preserving Hard-Core Invariant I1 without
//! duplicating execution rules.

use crate::{is_reachable_state, load_state_json, save_state_json};
use jaquay_ir::{
    BlockReason, CheckLockState, CompiledProgram, DialogueInstr, EmittedEffect, EmittedLine,
    EvalCtx, IrInlineCheckKind, RuntimeError, StepOutput, TransitionLabel, Value, WorldState,
    eval_check_active_modifiers, eval_check_pass_prob, eval_expr, explain_blocked_action,
    explain_blocked_dialogue, is_white_check_reopened, step_all_enabled,
};

/// Current presentation phase for a game dialogue UI.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PresenterPhase {
    /// Not in a dialogue and no buffered lines remain to display.
    Idle,
    /// At least one `EmittedLine` is buffered; inspect `current_line()` and call `advance_line()`
    /// on `[Continue]`.
    Speaking,
    /// All buffered lines for the current turn have been shown and a `Choice` group is active.
    AwaitingChoice,
}

/// Inline check kind attached to a dialogue choice option.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PresenterCheckKind {
    Passive,
    Red,
    White {
        /// Current value of the White check's watermark expression in `WorldState`, if evaluable.
        current_watermark: Option<i64>,
    },
}

/// Live lock/reopen status for an inline check guarding a choice.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PresenterCheckStatus {
    /// Ready to attempt (either never attempted, passive, or a White check whose watermark grew).
    Open,
    /// Already passed.
    Passed,
    /// White check failed at `locked_at`; reopens once `current > locked_at`.
    LockedUntilWatermark {
        locked_at: i64,
        current: Option<i64>,
    },
    /// One-shot Red check already failed (permanently locked).
    PermanentlyFailed,
}

/// One currently active situational modifier on an inline skill check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActiveCheckModifier {
    pub delta_num: i64,
    pub delta_den: u64,
    pub label: Option<String>,
}

/// UI-ready presentation metadata for a single dialogue choice in the active `Choice` group.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChoicePresentation {
    pub choice_idx: u16,
    pub label: String,
    /// Exact enabledness verified against `jaquay_ir::step_all_enabled`.
    pub available: bool,
    pub once_used: bool,
    pub check_name: Option<String>,
    pub check_kind: Option<PresenterCheckKind>,
    pub check_status: Option<PresenterCheckStatus>,
    /// Exact live reduced pass probability `(num, den)` for the check in current state.
    pub check_pass_prob: Option<(u64, u64)>,
    /// Currently active dynamic modifiers (`<<mod ...>>`) for UI tooltip display.
    pub active_modifiers: Vec<ActiveCheckModifier>,
    /// Human-readable reason when `!available` (e.g. locked check, once-used, or unmet guard).
    pub blocked_reason: Option<String>,
}

/// Structured blocked-precondition diagnostic with extracted diegetic `requires ... else "..."` hints.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockedHint {
    pub reason: BlockReason,
    pub summary: String,
    /// Author-supplied diegetic hint strings from failing `requires <expr> else "..."` clauses.
    pub hints: Vec<String>,
}

impl BlockedHint {
    pub fn from_reason(reason: BlockReason) -> Self {
        let summary = reason.to_string();
        let hints = match &reason {
            BlockReason::FailedRequires { clauses } => clauses
                .iter()
                .filter_map(|c| c.hint.clone())
                .collect(),
            _ => Vec::new(),
        };
        Self {
            reason,
            summary,
            hints,
        }
    }
}

/// Line-by-line interactive dialogue presenter backed directly by the verified `jaquay-ir` kernel.
#[derive(Debug, Clone)]
pub struct DialoguePresenter {
    program: CompiledProgram,
    state: WorldState,
    buffered_lines: Vec<EmittedLine>,
    line_cursor: usize,
    pending_events: Vec<String>,
    pending_effects: Vec<EmittedEffect>,
}

impl DialoguePresenter {
    /// Creates a presenter from a compiled program and a canonical `WorldState`.
    pub fn new(program: CompiledProgram, state: WorldState) -> Self {
        Self {
            program,
            state,
            buffered_lines: Vec::new(),
            line_cursor: 0,
            pending_events: Vec::new(),
            pending_effects: Vec::new(),
        }
    }

    /// Creates a presenter initialized to `program.initial_state()`.
    pub fn from_program(program: CompiledProgram) -> Self {
        let state = program.initial_state();
        Self::new(program, state)
    }

    pub fn program(&self) -> &CompiledProgram {
        &self.program
    }

    pub fn world_state(&self) -> &WorldState {
        &self.state
    }

    /// Replaces the underlying `WorldState` (e.g. after syncing from an external `GameRuntime`
    /// action/move) and clears any stale line/effect buffers.
    pub fn set_world_state(&mut self, state: WorldState) {
        self.state = state;
        self.clear_buffers();
    }

    /// Consumes the presenter and returns `(CompiledProgram, WorldState)`.
    pub fn into_parts(self) -> (CompiledProgram, WorldState) {
        (self.program, self.state)
    }

    fn clear_buffers(&mut self) {
        self.buffered_lines.clear();
        self.line_cursor = 0;
        self.pending_events.clear();
        self.pending_effects.clear();
    }

    /// Current UI presentation phase (`Idle`, `Speaking`, or `AwaitingChoice`).
    pub fn phase(&self) -> PresenterPhase {
        if self.line_cursor < self.buffered_lines.len() {
            PresenterPhase::Speaking
        } else if self.state.dialogue.is_some() {
            PresenterPhase::AwaitingChoice
        } else {
            PresenterPhase::Idle
        }
    }

    /// Currently visible dialogue line (if `phase() == PresenterPhase::Speaking`).
    pub fn current_line(&self) -> Option<&EmittedLine> {
        self.buffered_lines.get(self.line_cursor)
    }

    /// Number of unshown lines remaining (including `current_line()`).
    pub fn remaining_lines(&self) -> usize {
        self.buffered_lines.len().saturating_sub(self.line_cursor)
    }

    /// All lines buffered from the most recent dialogue step.
    pub fn buffered_lines(&self) -> &[EmittedLine] {
        &self.buffered_lines
    }

    /// Advances the line cursor by one line (call on `[Continue]`), returning the next line or
    /// `None` once all buffered lines have been revealed.
    pub fn advance_line(&mut self) -> Option<&EmittedLine> {
        if self.line_cursor < self.buffered_lines.len() {
            self.line_cursor += 1;
        }
        self.buffered_lines.get(self.line_cursor)
    }

    /// Fast-forwards past all remaining buffered lines immediately.
    pub fn skip_lines(&mut self) {
        self.line_cursor = self.buffered_lines.len();
    }

    /// Peeks at bare event names accumulated from dialogue steps.
    pub fn pending_events(&self) -> &[String] {
        &self.pending_events
    }

    /// Drains bare event names accumulated from dialogue steps.
    pub fn drain_events(&mut self) -> Vec<String> {
        std::mem::take(&mut self.pending_events)
    }

    /// Peeks at structured parameterized effects (`<<emit Name(args...)>>`) accumulated from steps.
    pub fn pending_effects(&self) -> &[EmittedEffect] {
        &self.pending_effects
    }

    /// Drains structured parameterized effects accumulated from dialogue steps.
    pub fn drain_effects(&mut self) -> Vec<EmittedEffect> {
        std::mem::take(&mut self.pending_effects)
    }

    /// Active dialogue node title if currently paused inside a dialogue.
    pub fn active_node_title(&self) -> Option<&str> {
        let cur = self.state.dialogue.as_ref()?;
        self.program
            .nodes
            .get(cur.node_id as usize)
            .map(|n| n.title.as_str())
    }

    /// Explains why dialogue `node_id` cannot currently be entered, with extracted diegetic hints.
    pub fn explain_blocked_dialogue(&self, node_id: u16) -> Option<BlockedHint> {
        explain_blocked_dialogue(&self.program, &self.state, node_id).map(BlockedHint::from_reason)
    }

    /// Explains why `action_id` with `args` cannot currently execute, with extracted diegetic hints.
    pub fn explain_blocked_action(&self, action_id: u16, args: &[Value]) -> Option<BlockedHint> {
        explain_blocked_action(&self.program, &self.state, action_id, args)
            .map(BlockedHint::from_reason)
    }

    /// Enters dialogue `node_id`, buffering its emitted lines and effects for line-by-line display.
    pub fn enter_dialogue(&mut self, node_id: u16) -> Result<(), RuntimeError> {
        self.enter_dialogue_with_outcomes(node_id, &[])
    }

    /// Enters dialogue by node `title`, buffering its emitted lines and effects.
    pub fn enter_dialogue_by_title(&mut self, title: &str) -> Result<(), RuntimeError> {
        let node = self
            .program
            .nodes
            .iter()
            .find(|n| n.title == title)
            .ok_or_else(|| RuntimeError::DialogueBlocked {
                node: title.to_string(),
                reason: BlockReason::UnknownDialogue { node_id: u16::MAX },
            })?;
        self.enter_dialogue(node.id)
    }

    /// Enters dialogue `node_id`, selecting a verified branch whose inline-check / nondet outcomes
    /// match `expected_outcomes` (empty slice selects the first enabled branch).
    pub fn enter_dialogue_with_outcomes(
        &mut self,
        node_id: u16,
        expected_outcomes: &[&str],
    ) -> Result<(), RuntimeError> {
        let node_name = self
            .program
            .nodes
            .get(node_id as usize)
            .map(|n| n.title.clone())
            .unwrap_or_else(|| format!("node#{node_id}"));
        if let Some(reason) = explain_blocked_dialogue(&self.program, &self.state, node_id) {
            return Err(RuntimeError::DialogueBlocked {
                node: node_name,
                reason,
            });
        }
        let enabled = step_all_enabled(&self.program, &self.state);
        let step = enabled
            .into_iter()
            .find(|s| match &s.label {
                TransitionLabel::EnterDialogue {
                    node_id: nid,
                    outcomes,
                    ..
                } => *nid == node_id && outcomes_match(outcomes, expected_outcomes),
                _ => false,
            })
            .ok_or(RuntimeError::DialogueBlocked {
                node: node_name,
                reason: BlockReason::UnknownDialogue { node_id },
            })?;
        self.apply_dialogue_step(step)
    }

    /// Returns metadata for every choice option in the active `Choice` group, including locked
    /// White/Red checks, once-used options, and unavailable guarded choices.
    ///
    /// Returns an empty vector when not paused at a `Choice` instruction.
    pub fn choices(&self) -> Vec<ChoicePresentation> {
        let Some(cursor) = self.state.dialogue.as_ref() else {
            return Vec::new();
        };
        let Some(node) = self.program.nodes.get(cursor.node_id as usize) else {
            return Vec::new();
        };
        let Some(DialogueInstr::Choice { options }) = node.instrs.get(cursor.pc as usize) else {
            return Vec::new();
        };

        // Ground availability directly in canonical `jaquay_ir::step_all_enabled` (Invariant I1).
        let enabled_indices: Vec<u16> = step_all_enabled(&self.program, &self.state)
            .into_iter()
            .filter_map(|s| match s.label {
                TransitionLabel::ChooseDialogue { choice_idx, .. } => Some(choice_idx),
                _ => None,
            })
            .collect();

        let ctx = EvalCtx {
            prog: &self.program,
            state: &self.state,
            post_state: None,
            old_vars: Some(cursor.entry_vars.as_slice()),
            quant_bindings: &[],
            locals: &[],
        };

        let mut out = Vec::with_capacity(options.len());
        for (idx, opt) in options.iter().enumerate() {
            let choice_idx = idx as u16;
            let available = enabled_indices.contains(&choice_idx);
            let once_used = opt
                .once_bit
                .is_some_and(|bit| self.state.once_choices.contains(bit));

            let mut check_name = None;
            let mut check_kind = None;
            let mut check_status = None;
            let mut check_pass_prob = None;
            let mut active_modifiers = Vec::new();
            let mut blocked_reason = None;

            let effective_check_id = opt.check_id.or_else(|| {
                match node.instrs.get(opt.target_pc as usize) {
                    Some(DialogueInstr::InlineCheck { check_id, .. }) => Some(*check_id),
                    _ => None,
                }
            });
            if let Some(cid) = effective_check_id
                && let Some(chk) = self.program.inline_checks.get(cid as usize)
            {
                check_name = Some(chk.name.clone());
                let old_vars = Some(cursor.entry_vars.as_slice());
                check_pass_prob =
                    eval_check_pass_prob(&self.program, &self.state, old_vars, cid).ok();
                if let Ok(mods) =
                    eval_check_active_modifiers(&self.program, &self.state, old_vars, cid)
                {
                    active_modifiers = mods
                        .into_iter()
                        .map(|(delta_num, delta_den, label)| ActiveCheckModifier {
                            delta_num,
                            delta_den,
                            label,
                        })
                        .collect();
                }
                let lock = self
                    .state
                    .check_locks
                    .get(cid as usize)
                    .cloned()
                    .unwrap_or(CheckLockState::Open);
                match &chk.kind {
                    IrInlineCheckKind::Passive => {
                        check_kind = Some(PresenterCheckKind::Passive);
                        check_status = Some(PresenterCheckStatus::Open);
                    }
                    IrInlineCheckKind::Red => {
                        check_kind = Some(PresenterCheckKind::Red);
                        check_status = Some(match lock {
                            CheckLockState::Open => PresenterCheckStatus::Open,
                            CheckLockState::Passed => PresenterCheckStatus::Passed,
                            CheckLockState::LockedPermanent
                            | CheckLockState::LockedAtWatermark(_)
                            | CheckLockState::LockedWithTriggers { .. } => {
                                PresenterCheckStatus::PermanentlyFailed
                            }
                        });
                    }
                    IrInlineCheckKind::White { watermark, .. } => {
                        let current_wm = match eval_expr(watermark, ctx) {
                            Ok(Value::Int(n)) => Some(n),
                            _ => None,
                        };
                        check_kind = Some(PresenterCheckKind::White {
                            current_watermark: current_wm,
                        });
                        check_status = Some(match &lock {
                            CheckLockState::Open => PresenterCheckStatus::Open,
                            CheckLockState::Passed => PresenterCheckStatus::Passed,
                            CheckLockState::LockedPermanent => {
                                PresenterCheckStatus::PermanentlyFailed
                            }
                            CheckLockState::LockedAtWatermark(locked_at) => {
                                if is_white_check_reopened(
                                    &self.program,
                                    &self.state,
                                    old_vars,
                                    cid,
                                    &lock,
                                )
                                .unwrap_or(false)
                                {
                                    PresenterCheckStatus::Open
                                } else {
                                    PresenterCheckStatus::LockedUntilWatermark {
                                        locked_at: *locked_at,
                                        current: current_wm,
                                    }
                                }
                            }
                            CheckLockState::LockedWithTriggers { watermark: locked_at, .. } => {
                                if is_white_check_reopened(
                                    &self.program,
                                    &self.state,
                                    old_vars,
                                    cid,
                                    &lock,
                                )
                                .unwrap_or(false)
                                {
                                    PresenterCheckStatus::Open
                                } else {
                                    PresenterCheckStatus::LockedUntilWatermark {
                                        locked_at: *locked_at,
                                        current: current_wm,
                                    }
                                }
                            }
                        });
                    }
                }
            }

            if !available {
                blocked_reason = if once_used {
                    Some("already selected (once)".into())
                } else if let Some(st) = check_status {
                    match st {
                        PresenterCheckStatus::Passed => Some("check already passed".into()),
                        PresenterCheckStatus::PermanentlyFailed => {
                            Some("permanently failed (Red check)".into())
                        }
                        PresenterCheckStatus::LockedUntilWatermark { locked_at, current } => {
                            match current {
                                Some(cur) => Some(format!(
                                    "locked until watermark > {locked_at} (currently {cur})"
                                )),
                                None => Some(format!("locked until watermark > {locked_at}")),
                            }
                        }
                        PresenterCheckStatus::Open => Some("choice condition not met".into()),
                    }
                } else {
                    Some("choice condition not met".into())
                };
            }

            out.push(ChoicePresentation {
                choice_idx,
                label: opt.label.clone(),
                available,
                once_used,
                check_name,
                check_kind,
                check_status,
                check_pass_prob,
                active_modifiers,
                blocked_reason,
            });
        }
        out
    }

    /// Returns `self.choices()` only once all buffered lines have been revealed
    /// (`phase() == PresenterPhase::AwaitingChoice`), or empty while still `Speaking`/`Idle`.
    pub fn visible_choices(&self) -> Vec<ChoicePresentation> {
        if self.phase() == PresenterPhase::AwaitingChoice {
            self.choices()
        } else {
            Vec::new()
        }
    }

    /// Selects `choice_idx` in the active `Choice` group, buffering the resulting turn's lines
    /// and effects for line-by-line presentation.
    pub fn choose(&mut self, choice_idx: u16) -> Result<(), RuntimeError> {
        self.choose_with_outcomes(choice_idx, &[])
    }

    /// Selects `choice_idx` matching `expected_outcomes` (e.g. `&["PickLock::Pass"]` or
    /// `&["PickLock::Fail"]` for a host-rolled inline skill check).
    pub fn choose_with_outcomes(
        &mut self,
        choice_idx: u16,
        expected_outcomes: &[&str],
    ) -> Result<(), RuntimeError> {
        let enabled = step_all_enabled(&self.program, &self.state);
        let step = enabled
            .into_iter()
            .find(|s| match &s.label {
                TransitionLabel::ChooseDialogue {
                    choice_idx: idx,
                    outcomes,
                    ..
                } => *idx == choice_idx && outcomes_match(outcomes, expected_outcomes),
                _ => false,
            })
            .ok_or(RuntimeError::ChoiceNotEnabled { choice_idx })?;
        self.apply_dialogue_step(step)
    }

    fn apply_dialogue_step(&mut self, step: StepOutput) -> Result<(), RuntimeError> {
        if let Some(v) = step.violation {
            return Err(RuntimeError::Violation(v));
        }
        self.state = step.next_state;
        self.buffered_lines = step.dialogue_lines;
        self.line_cursor = 0;
        self.pending_events.extend(step.emitted_events);
        self.pending_effects.extend(step.emitted_effects);
        Ok(())
    }

    /// Serializes the canonical `WorldState` (including `check_locks` and active dialogue frame)
    /// via `jaquay_runtime::save_state_json`.
    pub fn save_json(&self) -> String {
        save_state_json(&self.program, &self.state)
    }

    /// Restores `WorldState` via `jaquay_runtime::load_state_json`, clearing any buffered lines
    /// and pending effects on success (leaving presenter untouched on error).
    pub fn load_json(&mut self, json: &str) -> Result<(), RuntimeError> {
        let loaded = load_state_json(&self.program, json)?;
        self.state = loaded;
        self.clear_buffers();
        Ok(())
    }

    /// Restores `WorldState` via `jaquay_runtime::load_state_json` and additionally verifies
    /// reachability from the initial state (fail-closed if exploration exceeds `max_states`).
    pub fn load_json_reachable(
        &mut self,
        json: &str,
        max_states: usize,
    ) -> Result<(), RuntimeError> {
        let loaded = load_state_json(&self.program, json)?;
        if !is_reachable_state(&self.program, &loaded, max_states)? {
            return Err(RuntimeError::UnreachableState);
        }
        self.state = loaded;
        self.clear_buffers();
        Ok(())
    }
}

fn outcomes_match(actual: &[String], expected: &[&str]) -> bool {
    if expected.is_empty() {
        return true;
    }
    if actual.len() == expected.len() && actual.iter().zip(expected).all(|(a, e)| a == e) {
        return true;
    }
    // Also allow passing a suffix or subset in order (e.g. a single check outcome tag).
    expected.iter().all(|e| actual.iter().any(|a| a == e))
}
