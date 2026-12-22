//! Interactive host mini-games for `FightGuard` and `SolveRunePuzzle`.
//!
//! Neither mini-game mutates `WorldState` directly: each executes its own local gameplay
//! loop and returns an exhaustive outcome enum (`CombatOutcome` or `PuzzleOutcome`) to
//! `GameRuntime::perform_with_host`.

use crate::dungeon::{CombatOutcome, PuzzleOutcome};

#[derive(Debug, Clone)]
pub struct CombatSession {
    pub player_hp: i32,
    pub guard_hp: i32,
    pub turn: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CombatStep {
    Ongoing(String),
    Finished { outcome: CombatOutcome, summary: String },
}

impl CombatSession {
    pub fn start() -> Self {
        Self {
            player_hp: 10,
            guard_hp: 9,
            turn: 1,
        }
    }

    pub fn prompt(&self) -> String {
        format!(
            "[COMBAT Turn {}] You: {} HP | Sentinel: {} HP — commands: strike | heavy | guard | retreat",
            self.turn, self.player_hp, self.guard_hp
        )
    }

    pub fn handle(&mut self, cmd: &str) -> CombatStep {
        match cmd.trim().to_ascii_lowercase().as_str() {
            "strike" | "s" => {
                self.guard_hp = (self.guard_hp - 3).max(0);
                if self.guard_hp == 0 {
                    return CombatStep::Finished {
                        outcome: CombatOutcome::Win,
                        summary: "Your strike breaks the Sentinel's stance! Victory!".into(),
                    };
                }
                self.player_hp = (self.player_hp - 2).max(0);
                self.turn += 1;
                if self.player_hp == 0 {
                    return CombatStep::Finished {
                        outcome: CombatOutcome::Retreat,
                        summary: "The Sentinel overwhelms you — you retreat back to Entry!".into(),
                    };
                }
                CombatStep::Ongoing(format!(
                    "You strike for 3 dmg (Sentinel {} HP). Sentinel hits back for 2 dmg (You {} HP).",
                    self.guard_hp, self.player_hp
                ))
            }
            "heavy" | "h" => {
                self.guard_hp = (self.guard_hp - 5).max(0);
                if self.guard_hp == 0 {
                    return CombatStep::Finished {
                        outcome: CombatOutcome::Win,
                        summary: "Your heavy cleave shatters the Sentinel's armor! Victory!".into(),
                    };
                }
                self.player_hp = (self.player_hp - 3).max(0);
                self.turn += 1;
                if self.player_hp == 0 {
                    return CombatStep::Finished {
                        outcome: CombatOutcome::Retreat,
                        summary: "You overextended and must retreat back to Entry!".into(),
                    };
                }
                CombatStep::Ongoing(format!(
                    "Heavy cleave deals 5 dmg (Sentinel {} HP). Sentinel counters for 3 dmg (You {} HP).",
                    self.guard_hp, self.player_hp
                ))
            }
            "guard" | "g" | "block" => {
                self.guard_hp = (self.guard_hp - 2).max(0);
                self.turn += 1;
                if self.guard_hp == 0 {
                    return CombatStep::Finished {
                        outcome: CombatOutcome::Win,
                        summary: "You parry and riposte — the Sentinel falls! Victory!".into(),
                    };
                }
                CombatStep::Ongoing(format!(
                    "You parry cleanly (0 dmg taken) and riposte for 2 dmg (Sentinel {} HP).",
                    self.guard_hp
                ))
            }
            "retreat" | "r" | "flee" => CombatStep::Finished {
                outcome: CombatOutcome::Retreat,
                summary: "You disengage and retreat back to Entry.".into(),
            },
            _ => CombatStep::Ongoing(
                "Unknown combat command. Use: strike | heavy | guard | retreat".into(),
            ),
        }
    }
}

#[derive(Debug, Clone)]
pub struct RunePuzzleSession;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PuzzleStep {
    Finished { outcome: PuzzleOutcome, summary: String },
}

impl RunePuzzleSession {
    pub fn start() -> Self {
        Self
    }

    pub fn prompt(&self) -> String {
        "[RUNE PUZZLE] Three glyphs glow on the shrine pedestal:\n  \
         (L) The iron switch in the courtyard\n  \
         (S) The armored watcher before the gate\n  \
         (K) The rune forged at this altar\n\
         Enter the 3-letter seal sequence (e.g. LSK) or `abort`:"
            .into()
    }

    pub fn handle(&mut self, cmd: &str) -> PuzzleStep {
        let normalized: String = cmd
            .chars()
            .filter(|c| !c.is_whitespace() && *c != '-' && *c != ',')
            .map(|c| c.to_ascii_uppercase())
            .collect();
        if normalized == "LSK" {
            PuzzleStep::Finished {
                outcome: PuzzleOutcome::Solved,
                summary: "The three glyphs resonate in harmony! You claim the Rune Key (+5 gold)."
                    .into(),
            }
        } else if normalized == "ABORT" || normalized == "CANCEL" {
            PuzzleStep::Finished {
                outcome: PuzzleOutcome::Failed,
                summary: "You step back from the rune pedestal (you can retry anytime).".into(),
            }
        } else {
            PuzzleStep::Finished {
                outcome: PuzzleOutcome::Failed,
                summary: format!(
                    "The runes fizzle on '{normalized}'. Hint: Lever, Sentinel, Key (LSK)."
                ),
            }
        }
    }
}
