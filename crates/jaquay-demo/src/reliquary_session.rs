//! Playable `ReliquaryGame` session controller binding the generated 7-region `GameRuntime`,
//! `ReliquaryTilemap`, seeded sampling-without-replacement (`perform_sampled_with_host`),
//! host mini-games, Yarn dialogue, and fail-closed save/load.

use crate::reliquary::{
    CombatOutcome, DialogueNodeId, GameEvent, GameHost, GameRuntime, Lever, PuzzleOutcome, Region,
    Relic, StateSnapshot, Supply, WorldAction,
};
use crate::reliquary_tilemap::{ReliquaryStepOutcome, ReliquaryTilemap};
use crate::tilemap::{Dir, Pos};
use jaquay_ir::EmittedLine;

#[derive(Debug, Default, Clone)]
pub struct ReliquaryHost {
    pub recent_lines: Vec<EmittedLine>,
    pub recent_events: Vec<GameEvent>,
    pub all_events: Vec<GameEvent>,
}

impl ReliquaryHost {
    pub fn drain_turn(&mut self) -> (Vec<EmittedLine>, Vec<GameEvent>) {
        (
            std::mem::take(&mut self.recent_lines),
            std::mem::take(&mut self.recent_events),
        )
    }
}

impl GameHost for ReliquaryHost {
    fn on_event(&mut self, event: GameEvent) {
        self.recent_events.push(event);
        self.all_events.push(event);
    }

    fn on_line(&mut self, line: &EmittedLine) {
        self.recent_lines.push(line.clone());
    }
}

#[derive(Debug, Clone)]
pub struct ReliquaryOutput {
    pub messages: Vec<String>,
    pub lines: Vec<EmittedLine>,
    pub events: Vec<GameEvent>,
    pub picks: Vec<(String, String)>,
    pub quit: bool,
}

impl ReliquaryOutput {
    fn msg(s: impl Into<String>) -> Self {
        Self {
            messages: vec![s.into()],
            lines: Vec::new(),
            events: Vec::new(),
            picks: Vec::new(),
            quit: false,
        }
    }
}

#[derive(Debug, Clone)]
pub struct WardenCombat {
    pub player_hp: i32,
    pub enemy_hp: i32,
    pub whetstone_bonus: bool,
}

#[derive(Debug, Clone)]
pub enum ReliquaryMode {
    Explore,
    Dialogue,
    WardenCombat(WardenCombat),
    ChimePuzzle,
}

pub struct ReliquaryGame {
    pub runtime: GameRuntime,
    pub tilemap: ReliquaryTilemap,
    pub player_pos: Pos,
    pub host: ReliquaryHost,
    pub mode: ReliquaryMode,
    pub rng_state: u64,
}

impl ReliquaryGame {
    pub fn new(seed: u64) -> Self {
        let runtime = GameRuntime::new();
        let start = runtime.snapshot().loc;
        Self {
            runtime,
            tilemap: ReliquaryTilemap::faithful(),
            player_pos: ReliquaryTilemap::spawn_pos(start),
            host: ReliquaryHost::default(),
            mode: ReliquaryMode::Explore,
            rng_state: seed,
        }
    }

    pub fn snapshot(&self) -> StateSnapshot {
        self.runtime.snapshot()
    }

    fn format_relics(mask: jaquay_ir::BitSet256) -> String {
        let names: Vec<&str> = Relic::ALL
            .iter()
            .filter(|r| mask.contains(r.id() as u32))
            .map(|r| r.variant_name())
            .collect();
        if names.is_empty() {
            "none".into()
        } else {
            names.join(", ")
        }
    }

    fn format_supplies(mask: jaquay_ir::BitSet256) -> String {
        let names: Vec<&str> = Supply::ALL
            .iter()
            .filter(|s| mask.contains(s.id() as u32))
            .map(|s| s.variant_name())
            .collect();
        if names.is_empty() {
            "none".into()
        } else {
            names.join(", ")
        }
    }

    pub fn has_relic(&self, r: Relic) -> bool {
        self.snapshot().drawn_relics.contains(r.id() as u32)
    }

    pub fn has_supply(&self, s: Supply) -> bool {
        self.snapshot().drawn_supplies.contains(s.id() as u32)
    }

    pub fn render_screen(&self) -> String {
        let snap = self.snapshot();
        let mut out = String::new();
        out.push_str("========================================================================\n");
        out.push_str("  JAQUAYSCRIPT PLAYABLE DEMO — THE SUNKEN RELIQUARY (7 Regions, 2 Pools)\n");
        out.push_str("========================================================================\n");
        out.push_str(&self.tilemap.render(&snap, self.player_pos));
        out.push_str(&format!(
            "  Region: {:?} ({},{}) | Gold: {} | Warden HP: {}{} | Chimes: {} | Crown: {}\n",
            snap.loc,
            self.player_pos.x,
            self.player_pos.y,
            snap.gold,
            snap.warden_hp,
            if snap.warden_alive { "" } else { " (defeated)" },
            if snap.chimes_tuned { "TUNED" } else { "untuned" },
            if snap.has_crown { "CLAIMED!" } else { "unclaimed" },
        ));
        out.push_str(&format!(
            "  Relic Urn ({} left): [{}] | Drawn: [{}]\n",
            snap.relic_urn.count_ones(),
            Self::format_relics(snap.relic_urn),
            Self::format_relics(snap.drawn_relics),
        ));
        out.push_str(&format!(
            "  Supply Cache ({} left): [{}] | Drawn: [{}] | Curse: {}\n",
            snap.supply_cache.count_ones(),
            Self::format_supplies(snap.supply_cache),
            Self::format_supplies(snap.drawn_supplies),
            if !self.has_relic(Relic::CursedIdol) {
                "none"
            } else if snap.curse_cleansed {
                "CLEANSED"
            } else {
                "ACTIVE (purify at Shrine!)"
            },
        ));
        match &self.mode {
            ReliquaryMode::Explore => {
                let open: Vec<String> = self
                    .runtime
                    .open_nav_edges()
                    .into_iter()
                    .filter(|(from, _)| *from == snap.loc)
                    .map(|(_, to)| format!("{to:?}"))
                    .collect();
                out.push_str(&format!("  Open exits: {}\n", open.join(", ")));
                out.push_str("  Commands: n/s/e/w | go <Region> | draw [Relic] | scavenge [Supply] | talk\n");
                out.push_str("            pull <portcullis|lift> | fight | chimes | purify | claim | verify | save/load <f> | quit\n");
            }
            ReliquaryMode::Dialogue => {
                out.push_str("  -- DIALOGUE CHOICES --\n");
                for (idx, label) in self.runtime.available_choices() {
                    out.push_str(&format!("    [{idx}] {label}\n"));
                }
                out.push_str("  Enter choice number:\n");
            }
            ReliquaryMode::WardenCombat(c) => {
                out.push_str(&format!(
                    "  -- COMBAT: Stone Warden (HP {}/2) | Your HP: {} | Whetstone: {} --\n",
                    c.enemy_hp,
                    c.player_hp,
                    if c.whetstone_bonus { "YES (2x dmg!)" } else { "no" }
                ));
                out.push_str("  Commands: strike | retreat\n");
            }
            ReliquaryMode::ChimePuzzle => {
                out.push_str("  -- SCRIPTORIUM CHIME PUZZLE --\n");
                out.push_str("  Strike the ascending harmonic triad (hint: C E G), or enter any other chord to jam:\n");
            }
        }
        out
    }

    pub fn save_json(&self) -> String {
        self.runtime.save_json()
    }

    pub fn load_json_reachable(&mut self, json: &str) -> Result<(), jaquay_ir::RuntimeError> {
        self.runtime.load_json_reachable(json, 100_000)?;
        let snap = self.snapshot();
        self.player_pos = ReliquaryTilemap::spawn_pos(snap.loc);
        self.mode = if snap.in_dialogue {
            ReliquaryMode::Dialogue
        } else {
            ReliquaryMode::Explore
        };
        Ok(())
    }

    pub fn run_script(&mut self, commands: &[&str]) -> Vec<ReliquaryOutput> {
        let mut outs = Vec::with_capacity(commands.len());
        for &cmd in commands {
            let out = self.handle_command(cmd);
            let quit = out.quit;
            outs.push(out);
            if quit {
                break;
            }
        }
        outs
    }

    pub fn handle_command(&mut self, raw: &str) -> ReliquaryOutput {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return ReliquaryOutput::msg("Enter a command (or 'quit').");
        }
        if trimmed.eq_ignore_ascii_case("quit") || trimmed.eq_ignore_ascii_case("q") {
            return ReliquaryOutput {
                messages: vec!["Exiting Sunken Reliquary demo.".into()],
                lines: Vec::new(),
                events: Vec::new(),
                picks: Vec::new(),
                quit: true,
            };
        }

        match self.mode.clone() {
            ReliquaryMode::Dialogue => self.handle_dialogue_cmd(trimmed),
            ReliquaryMode::WardenCombat(_) => self.handle_combat_cmd(trimmed),
            ReliquaryMode::ChimePuzzle => self.handle_chime_cmd(trimmed),
            ReliquaryMode::Explore => self.handle_explore_cmd(trimmed),
        }
    }

    fn finish_turn(
        &mut self,
        msg: impl Into<String>,
        picks: Vec<(String, String)>,
    ) -> ReliquaryOutput {
        let (lines, events) = self.host.drain_turn();
        ReliquaryOutput {
            messages: vec![msg.into()],
            lines,
            events,
            picks,
            quit: false,
        }
    }

    fn handle_explore_cmd(&mut self, cmd: &str) -> ReliquaryOutput {
        let parts: Vec<&str> = cmd.split_whitespace().collect();
        let head = parts[0].to_ascii_lowercase();

        match head.as_str() {
            "n" | "north" => self.step_dir(Dir::North),
            "s" | "south" => self.step_dir(Dir::South),
            "e" | "east" => self.step_dir(Dir::East),
            "w" | "west" => self.step_dir(Dir::West),
            "go" | "move" => {
                let Some(dest_name) = parts.get(1) else {
                    return ReliquaryOutput::msg("Usage: go <Gate|Atrium|Armory|Catacomb|Shrine|Scriptorium|Sanctum>");
                };
                let Some(dest) = parse_region(dest_name) else {
                    return ReliquaryOutput::msg(format!("Unknown region '{dest_name}'."));
                };
                let snap = self.snapshot();
                if !self.tilemap.can_walk_direct(&snap, snap.loc, dest) {
                    return ReliquaryOutput::msg(format!(
                        "Tilemap blocks direct passage from {:?} to {dest:?}.",
                        snap.loc
                    ));
                }
                match self.runtime.move_to_with_host(dest, &mut self.host) {
                    Ok(_) => {
                        self.player_pos = ReliquaryTilemap::spawn_pos(dest);
                        self.finish_turn(format!("Moved to {dest:?}."), vec![])
                    }
                    Err(e) => ReliquaryOutput::msg(format!("Move rejected by runtime: {e}")),
                }
            }
            "draw" => {
                let res = if let Some(pick_name) = parts.get(1) {
                    self.runtime.perform_with_pick_name_with_host(
                        WorldAction::DrawRelic,
                        pick_name,
                        &mut self.host,
                    )
                } else {
                    self.runtime.perform_sampled_with_host(
                        WorldAction::DrawRelic,
                        &mut self.rng_state,
                        &mut self.host,
                    )
                };
                match res {
                    Ok(summary) => {
                        let drawn = summary
                            .picks
                            .first()
                            .map(|(_, v)| v.as_str())
                            .unwrap_or("unknown");
                        let rem = self.snapshot().relic_urn.count_ones();
                        self.finish_turn(
                            format!("Sampled [{drawn}] from Relic Urn without replacement ({rem} left)."),
                            summary.picks,
                        )
                    }
                    Err(e) => ReliquaryOutput::msg(format!("DrawRelic rejected: {e}")),
                }
            }
            "scavenge" => {
                let res = if let Some(pick_name) = parts.get(1) {
                    self.runtime.perform_with_pick_name_with_host(
                        WorldAction::ScavengeCache,
                        pick_name,
                        &mut self.host,
                    )
                } else {
                    self.runtime.perform_sampled_with_host(
                        WorldAction::ScavengeCache,
                        &mut self.rng_state,
                        &mut self.host,
                    )
                };
                match res {
                    Ok(summary) => {
                        if let Some((_, v)) = summary.picks.first() {
                            let rem = self.snapshot().supply_cache.count_ones();
                            let v = v.clone();
                            self.finish_turn(
                                format!("Scavenged [{v}] from Supply Cache without replacement ({rem} left)."),
                                summary.picks,
                            )
                        } else {
                            self.finish_turn(
                                "The Supply Cache is completely empty (else branch).",
                                summary.picks,
                            )
                        }
                    }
                    Err(e) => ReliquaryOutput::msg(format!("ScavengeCache rejected: {e}")),
                }
            }
            "pull" => {
                let lever = match parts.get(1).map(|s| s.to_ascii_lowercase()).as_deref() {
                    Some("portcullis") => Lever::Portcullis,
                    Some("lift") | Some("sanctumlift") => Lever::SanctumLift,
                    None => {
                        if self.snapshot().loc == Region::Sanctum {
                            Lever::SanctumLift
                        } else {
                            Lever::Portcullis
                        }
                    }
                    Some(other) => {
                        return ReliquaryOutput::msg(format!(
                            "Unknown lever '{other}' (expected portcullis or lift)."
                        ));
                    }
                };
                match self
                    .runtime
                    .perform_with_host(WorldAction::PullLever(lever), &mut self.host)
                {
                    Ok(s) => self.finish_turn(format!("Pulled {lever:?} lever."), s.picks),
                    Err(e) => ReliquaryOutput::msg(format!("PullLever rejected: {e}")),
                }
            }
            "fight" => {
                let snap = self.snapshot();
                if snap.loc != Region::Catacomb || !snap.warden_alive || snap.has_crown {
                    return ReliquaryOutput::msg(
                        "No active Stone Warden to fight here (enter Catacomb while Warden is alive).",
                    );
                }
                let whetstone = self.has_supply(Supply::Whetstone);
                self.mode = ReliquaryMode::WardenCombat(WardenCombat {
                    player_hp: 10,
                    enemy_hp: snap.warden_hp as i32,
                    whetstone_bonus: whetstone,
                });
                ReliquaryOutput::msg("Engaged the Stone Warden! Use 'strike' or 'retreat'.")
            }
            "chimes" | "puzzle" => {
                let snap = self.snapshot();
                if snap.loc != Region::Scriptorium || snap.chimes_tuned || snap.has_crown {
                    return ReliquaryOutput::msg(
                        "Cannot tune chimes here (must be in Scriptorium while chimes are untuned).",
                    );
                }
                if !self.has_relic(Relic::SunSigil) && !self.has_supply(Supply::OilFlask) {
                    return ReliquaryOutput::msg(
                        "The chimes are rusted shut—draw SunSigil or scavenge OilFlask first.",
                    );
                }
                self.mode = ReliquaryMode::ChimePuzzle;
                ReliquaryOutput::msg("Approached the Scriptorium Chimes. Enter chord (e.g. 'C E G').")
            }
            "purify" => match self
                .runtime
                .perform_with_host(WorldAction::PurifyCurse, &mut self.host)
            {
                Ok(s) => self.finish_turn("The Shrine waters cleanse the CursedIdol!", s.picks),
                Err(e) => ReliquaryOutput::msg(format!("PurifyCurse rejected: {e}")),
            },
            "claim" => match self
                .runtime
                .perform_with_host(WorldAction::ClaimCrown, &mut self.host)
            {
                Ok(s) => self.finish_turn("You claimed the Sunken Crown! Victory!", s.picks),
                Err(e) => ReliquaryOutput::msg(format!("ClaimCrown rejected: {e}")),
            },
            "talk" => match self
                .runtime
                .talk_with_host(DialogueNodeId::Curator, &mut self.host)
            {
                Ok(_) => {
                    if self.snapshot().in_dialogue {
                        self.mode = ReliquaryMode::Dialogue;
                    }
                    self.finish_turn("Speaking with Curator.", vec![])
                }
                Err(e) => ReliquaryOutput::msg(format!("Cannot talk here: {e}")),
            },
            "verify" => match self.runtime.verify_navmap_all_reachable(&self.tilemap) {
                Ok(cov) => ReliquaryOutput::msg(format!(
                    "NavMap contract OK: {} reachable states, {} configurations, {} edge queries.",
                    cov.states_explored, cov.configurations_checked, cov.edge_queries
                )),
                Err(errs) => ReliquaryOutput::msg(format!(
                    "NavMap contract FAILED ({} error(s)): {}",
                    errs.len(),
                    errs.join("; ")
                )),
            },
            "save" => {
                let Some(path) = parts.get(1) else {
                    return ReliquaryOutput::msg(self.save_json());
                };
                match std::fs::write(path, self.save_json()) {
                    Ok(()) => ReliquaryOutput::msg(format!("Saved verified state to {path}.")),
                    Err(e) => ReliquaryOutput::msg(format!("Save failed: {e}")),
                }
            }
            "load" => {
                let Some(path) = parts.get(1) else {
                    return ReliquaryOutput::msg("Usage: load <path>");
                };
                match std::fs::read_to_string(path)
                    .map_err(|e| e.to_string())
                    .and_then(|s| self.load_json_reachable(&s).map_err(|e| e.to_string()))
                {
                    Ok(()) => ReliquaryOutput::msg(format!("Loaded verified reachable state from {path}.")),
                    Err(e) => ReliquaryOutput::msg(format!("Load rejected: {e}")),
                }
            }
            other => ReliquaryOutput::msg(format!("Unknown command '{other}'.")),
        }
    }

    fn step_dir(&mut self, dir: Dir) -> ReliquaryOutput {
        let snap = self.snapshot();
        match self.tilemap.try_step(&snap, self.player_pos, dir) {
            ReliquaryStepOutcome::Blocked(reason) => ReliquaryOutput::msg(reason),
            ReliquaryStepOutcome::Moved {
                pos,
                entered_region: None,
            } => {
                self.player_pos = pos;
                ReliquaryOutput::msg(format!("Stepped {dir:?} to ({},{}).", pos.x, pos.y))
            }
            ReliquaryStepOutcome::Moved {
                pos,
                entered_region: Some(new_region),
            } => match self.runtime.move_to_with_host(new_region, &mut self.host) {
                Ok(_) => {
                    self.player_pos = pos;
                    self.finish_turn(format!("Entered {new_region:?}."), vec![])
                }
                Err(e) => ReliquaryOutput::msg(format!("Runtime rejected region transition: {e}")),
            },
        }
    }

    fn handle_dialogue_cmd(&mut self, cmd: &str) -> ReliquaryOutput {
        let Ok(choice_idx) = cmd.parse::<u16>() else {
            return ReliquaryOutput::msg("Enter the numeric choice index shown above.");
        };
        match self.runtime.choose_with_host(choice_idx, &mut self.host) {
            Ok(_) => {
                if !self.snapshot().in_dialogue {
                    self.mode = ReliquaryMode::Explore;
                }
                self.finish_turn(format!("Selected dialogue choice {choice_idx}."), vec![])
            }
            Err(e) => ReliquaryOutput::msg(format!("Choice rejected: {e}")),
        }
    }

    fn handle_combat_cmd(&mut self, cmd: &str) -> ReliquaryOutput {
        let lower = cmd.to_ascii_lowercase();
        let outcome = if lower == "strike" || lower == "attack" {
            CombatOutcome::Win
        } else if lower == "retreat" || lower == "flee" {
            CombatOutcome::Retreat
        } else {
            return ReliquaryOutput::msg("Combat commands: strike | retreat");
        };

        self.mode = ReliquaryMode::Explore;
        match self
            .runtime
            .perform_with_host(WorldAction::FightWarden(outcome), &mut self.host)
        {
            Ok(s) => {
                let new_loc = self.snapshot().loc;
                if self.tilemap.region_at(self.player_pos) != Some(new_loc) {
                    self.player_pos = ReliquaryTilemap::spawn_pos(new_loc);
                }
                let msg = match outcome {
                    CombatOutcome::Win => {
                        if self.snapshot().warden_alive {
                            format!(
                                "You wounded the Stone Warden! ({} HP remaining)",
                                self.snapshot().warden_hp
                            )
                        } else {
                            "You defeated the Stone Warden! The Sanctum gate unseals.".into()
                        }
                    }
                    CombatOutcome::Retreat => {
                        "The Stone Warden drives you back up the chute to the Atrium.".into()
                    }
                };
                self.finish_turn(msg, s.picks)
            }
            Err(e) => ReliquaryOutput::msg(format!("FightWarden rejected: {e}")),
        }
    }

    fn handle_chime_cmd(&mut self, cmd: &str) -> ReliquaryOutput {
        let normalized: String = cmd
            .chars()
            .filter(|c| !c.is_whitespace())
            .map(|c| c.to_ascii_uppercase())
            .collect();
        let outcome = if normalized == "CEG" {
            PuzzleOutcome::Solved
        } else {
            PuzzleOutcome::Jammed
        };
        self.mode = ReliquaryMode::Explore;
        match self
            .runtime
            .perform_with_host(WorldAction::TuneChimes(outcome), &mut self.host)
        {
            Ok(s) => {
                let msg = match outcome {
                    PuzzleOutcome::Solved => {
                        "The chimes resonate cleanly (C-E-G)! The Scriptorium seal answers."
                    }
                    PuzzleOutcome::Jammed => {
                        "Discordant clang! The chimes jam (no penalty; you may try again)."
                    }
                };
                self.finish_turn(msg, s.picks)
            }
            Err(e) => ReliquaryOutput::msg(format!("TuneChimes rejected: {e}")),
        }
    }
}

fn parse_region(s: &str) -> Option<Region> {
    match s.to_ascii_lowercase().as_str() {
        "gate" => Some(Region::Gate),
        "atrium" => Some(Region::Atrium),
        "armory" => Some(Region::Armory),
        "catacomb" => Some(Region::Catacomb),
        "shrine" => Some(Region::Shrine),
        "scriptorium" => Some(Region::Scriptorium),
        "sanctum" => Some(Region::Sanctum),
        _ => None,
    }
}
