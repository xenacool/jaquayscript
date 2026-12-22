//! Playable `DungeonGame` session controller binding `GameRuntime`, `DungeonTilemap`,
//! `GameHost`, Yarn dialogue, interactive mini-games, and fail-closed save/load.

use crate::dungeon::{
    DialogueNodeId, GameEvent, GameHost, GameRuntime, Item, NavMapEngine, Region, StateSnapshot,
    WorldAction,
};
use crate::minigames::{CombatSession, CombatStep, PuzzleStep, RunePuzzleSession};
use crate::tilemap::{Dir, DungeonTilemap, Pos, StepOutcome};
use jaquay_ir::EmittedLine;

#[derive(Debug, Default, Clone)]
pub struct DemoHost {
    pub recent_lines: Vec<EmittedLine>,
    pub recent_events: Vec<GameEvent>,
    pub all_events: Vec<GameEvent>,
}

impl DemoHost {
    pub fn drain_turn(&mut self) -> (Vec<EmittedLine>, Vec<GameEvent>) {
        (
            std::mem::take(&mut self.recent_lines),
            std::mem::take(&mut self.recent_events),
        )
    }
}

impl GameHost for DemoHost {
    fn on_event(&mut self, event: GameEvent) {
        self.recent_events.push(event);
        self.all_events.push(event);
    }

    fn on_line(&mut self, line: &EmittedLine) {
        self.recent_lines.push(line.clone());
    }
}

#[derive(Debug, Clone)]
pub enum GameMode {
    Explore,
    Dialogue,
    Combat(CombatSession),
    RunePuzzle(RunePuzzleSession),
}

#[derive(Debug, Clone)]
pub struct CommandOutput {
    pub messages: Vec<String>,
    pub lines: Vec<EmittedLine>,
    pub events: Vec<GameEvent>,
    pub quit: bool,
}

impl CommandOutput {
    fn msg(s: impl Into<String>) -> Self {
        Self {
            messages: vec![s.into()],
            lines: Vec::new(),
            events: Vec::new(),
            quit: false,
        }
    }
}

pub struct DungeonGame {
    pub runtime: GameRuntime,
    pub tilemap: DungeonTilemap,
    pub player_pos: Pos,
    pub host: DemoHost,
    pub mode: GameMode,
}

impl DungeonGame {
    pub fn new() -> Self {
        let runtime = GameRuntime::new();
        let start_region = runtime.snapshot().loc;
        Self {
            runtime,
            tilemap: DungeonTilemap::faithful(),
            player_pos: DungeonTilemap::spawn_pos(start_region),
            host: DemoHost::default(),
            mode: GameMode::Explore,
        }
    }

    pub fn snapshot(&self) -> StateSnapshot {
        self.runtime.snapshot()
    }

    pub fn has_key(&self) -> bool {
        self.snapshot().inv.contains(Item::Key.id() as u32)
    }

    pub fn has_torch(&self) -> bool {
        self.snapshot().inv.contains(Item::Torch.id() as u32)
    }

    pub fn render_screen(&self) -> String {
        let snap = self.snapshot();
        let mut out = String::new();
        out.push_str("================================================================\n");
        out.push_str("  JAQUAYSCRIPT PLAYABLE DEMO — MINI JAQUAYS DUNGEON\n");
        out.push_str("================================================================\n");
        out.push_str(&self.tilemap.render(&snap, self.player_pos));
        let mut items = Vec::new();
        if self.has_torch() {
            items.push("Torch");
        }
        if self.has_key() {
            items.push("Key");
        }
        out.push_str(&format!(
            "  Region: {:?} ({},{}) | Gold: {} | Items: [{}]\n",
            snap.loc,
            self.player_pos.x,
            self.player_pos.y,
            snap.gold,
            items.join(", ")
        ));
        out.push_str(&format!(
            "  Seals: Lever={} GuardDefeated={} Key={} | Relic={}\n",
            if snap.lever_pulled { "YES" } else { "no" },
            if !snap.guard_alive { "YES" } else { "no" },
            if self.has_key() { "YES" } else { "no" },
            if snap.has_relic { "CLAIMED!" } else { "unclaimed" },
        ));
        match &self.mode {
            GameMode::Explore => {
                let open: Vec<String> = self
                    .runtime
                    .open_nav_edges()
                    .into_iter()
                    .filter(|(from, _)| *from == snap.loc)
                    .map(|(_, to)| format!("{to:?}"))
                    .collect();
                out.push_str(&format!("  Open exits: {}\n", open.join(", ")));
                out.push_str("  Commands: n/s/e/w | go <Region> | talk | pull | fight | puzzle | verify | save <file> | load <file> | quit\n");
            }
            GameMode::Dialogue => {
                out.push_str("  [DIALOGUE] Choose an option by number:\n");
                for (idx, label) in self.runtime.available_choices() {
                    out.push_str(&format!("    [{idx}] {label}\n"));
                }
            }
            GameMode::Combat(c) => {
                out.push_str(&format!("  {}\n", c.prompt()));
            }
            GameMode::RunePuzzle(p) => {
                out.push_str(&format!("  {}\n", p.prompt()));
            }
        }
        out
    }

    pub fn save_json(&self) -> String {
        self.runtime.save_json()
    }

    pub fn load_json_reachable(&mut self, json: &str) -> Result<(), jaquay_ir::RuntimeError> {
        self.runtime.load_json_reachable(json, 100_000)?;
        let snap = self.runtime.snapshot();
        self.player_pos = DungeonTilemap::spawn_pos(snap.loc);
        self.mode = if snap.in_dialogue {
            GameMode::Dialogue
        } else {
            GameMode::Explore
        };
        Ok(())
    }

    pub fn handle_command(&mut self, raw: &str) -> CommandOutput {
        let input = raw.trim();
        if input.is_empty() {
            return CommandOutput::msg("Enter a command (`help` for options).");
        }
        if matches!(input.to_ascii_lowercase().as_str(), "quit" | "exit" | "q") {
            return CommandOutput {
                messages: vec!["Farewell, traveler.".into()],
                lines: Vec::new(),
                events: Vec::new(),
                quit: true,
            };
        }

        match self.mode.clone() {
            GameMode::Dialogue => self.handle_dialogue_input(input),
            GameMode::Combat(mut session) => {
                let step = session.handle(input);
                match step {
                    CombatStep::Ongoing(msg) => {
                        self.mode = GameMode::Combat(session);
                        CommandOutput::msg(msg)
                    }
                    CombatStep::Finished { outcome, summary } => {
                        self.mode = GameMode::Explore;
                        match self
                            .runtime
                            .perform_with_host(WorldAction::FightGuard(outcome), &mut self.host)
                        {
                            Ok(_) => {
                                let new_loc = self.runtime.snapshot().loc;
                                if self.tilemap.region_at(self.player_pos) != Some(new_loc) {
                                    self.player_pos = DungeonTilemap::spawn_pos(new_loc);
                                }
                                let (lines, events) = self.host.drain_turn();
                                CommandOutput {
                                    messages: vec![summary],
                                    lines,
                                    events,
                                    quit: false,
                                }
                            }
                            Err(e) => CommandOutput::msg(format!("Runtime rejected combat result: {e}")),
                        }
                    }
                }
            }
            GameMode::RunePuzzle(mut session) => {
                let PuzzleStep::Finished { outcome, summary } = session.handle(input);
                self.mode = GameMode::Explore;
                match self
                    .runtime
                    .perform_with_host(WorldAction::SolveRunePuzzle(outcome), &mut self.host)
                {
                    Ok(_) => {
                        let (lines, events) = self.host.drain_turn();
                        CommandOutput {
                            messages: vec![summary],
                            lines,
                            events,
                            quit: false,
                        }
                    }
                    Err(e) => CommandOutput::msg(format!("Runtime rejected puzzle result: {e}")),
                }
            }
            GameMode::Explore => self.handle_explore_input(input),
        }
    }

    fn handle_dialogue_input(&mut self, input: &str) -> CommandOutput {
        let Ok(idx) = input.parse::<u16>() else {
            return CommandOutput::msg("Enter a numeric dialogue choice index.");
        };
        match self.runtime.choose_with_host(idx, &mut self.host) {
            Ok(_) => {
                let (lines, events) = self.host.drain_turn();
                if !self.runtime.snapshot().in_dialogue {
                    self.mode = GameMode::Explore;
                }
                let messages = if self.runtime.snapshot().has_relic
                    && events.contains(&GameEvent::GrantRelic)
                {
                    vec!["You claimed the Relic! Take the escape chute (^) back to Entry.".into()]
                } else {
                    Vec::new()
                };
                CommandOutput {
                    messages,
                    lines,
                    events,
                    quit: false,
                }
            }
            Err(e) => CommandOutput::msg(format!("Choice unavailable: {e}")),
        }
    }

    fn handle_explore_input(&mut self, input: &str) -> CommandOutput {
        let mut parts = input.split_whitespace();
        let verb = parts.next().unwrap_or("").to_ascii_lowercase();
        let arg = parts.next();

        match verb.as_str() {
            "n" | "north" | "up" => self.step_dir(Dir::North),
            "s" | "south" | "down" => self.step_dir(Dir::South),
            "e" | "east" | "right" => self.step_dir(Dir::East),
            "w" | "west" | "left" => self.step_dir(Dir::West),
            "go" | "move" => {
                let Some(dest_name) = arg else {
                    return CommandOutput::msg("Usage: go <Entry|Courtyard|Shrine|Vault>");
                };
                let Some(dest) = parse_region(dest_name) else {
                    return CommandOutput::msg(format!("Unknown region '{dest_name}'."));
                };
                self.move_to_region(dest)
            }
            "pull" | "lever" => {
                match self
                    .runtime
                    .perform_with_host(WorldAction::PullLever, &mut self.host)
                {
                    Ok(_) => {
                        let (lines, events) = self.host.drain_turn();
                        CommandOutput {
                            messages: vec!["You pull the heavy iron lever in the Courtyard.".into()],
                            lines,
                            events,
                            quit: false,
                        }
                    }
                    Err(e) => CommandOutput::msg(format!("Cannot pull lever: {e}")),
                }
            }
            "fight" | "guard" => {
                let snap = self.snapshot();
                if snap.loc != Region::Courtyard || !snap.guard_alive {
                    return CommandOutput::msg("There is no living Sentinel to fight here.");
                }
                let session = CombatSession::start();
                let prompt = session.prompt();
                self.mode = GameMode::Combat(session);
                CommandOutput::msg(prompt)
            }
            "puzzle" | "rune" | "solve" => {
                let snap = self.snapshot();
                if snap.loc != Region::Shrine || self.has_key() {
                    return CommandOutput::msg("No unsolved rune puzzle here.");
                }
                let session = RunePuzzleSession::start();
                let prompt = session.prompt();
                self.mode = GameMode::RunePuzzle(session);
                CommandOutput::msg(prompt)
            }
            "talk" | "speak" => {
                let node = match arg {
                    Some(name) => match name.to_ascii_lowercase().as_str() {
                        "shrinesage" | "sage" => Some(DialogueNodeId::ShrineSage),
                        "vaultkeeper" | "keeper" => Some(DialogueNodeId::VaultKeeper),
                        "ancienthistory" => Some(DialogueNodeId::AncientHistory),
                        _ => None,
                    },
                    None => match self.snapshot().loc {
                        Region::Shrine => Some(DialogueNodeId::ShrineSage),
                        Region::Vault => Some(DialogueNodeId::VaultKeeper),
                        _ => None,
                    },
                };
                let Some(node) = node else {
                    return CommandOutput::msg("Nobody to talk to here (Sage is in Shrine, Keeper is in Vault).");
                };
                match self.runtime.talk_with_host(node, &mut self.host) {
                    Ok(_) => {
                        let (lines, events) = self.host.drain_turn();
                        if self.runtime.snapshot().in_dialogue {
                            self.mode = GameMode::Dialogue;
                        }
                        CommandOutput {
                            messages: Vec::new(),
                            lines,
                            events,
                            quit: false,
                        }
                    }
                    Err(e) => CommandOutput::msg(format!("Cannot talk: {e}")),
                }
            }
            "verify" => match self.runtime.verify_navmap_contract(&self.tilemap) {
                Ok(()) => CommandOutput::msg(
                    "NavMap contract OK: live 2D tilemap BFS matches verified NavMap in current state.",
                ),
                Err(errs) => CommandOutput::msg(format!("NavMap contract MISMATCH: {}", errs.join("; "))),
            },
            "save" => {
                let Some(path) = arg else {
                    return CommandOutput::msg("Usage: save <path>");
                };
                let json = self.save_json();
                match std::fs::write(path, json) {
                    Ok(()) => CommandOutput::msg(format!("Saved verified checksummed state to {path}.")),
                    Err(e) => CommandOutput::msg(format!("Failed to write save file: {e}")),
                }
            }
            "load" => {
                let Some(path) = arg else {
                    return CommandOutput::msg("Usage: load <path>");
                };
                match std::fs::read_to_string(path) {
                    Ok(json) => match self.load_json_reachable(&json) {
                        Ok(()) => CommandOutput::msg(format!(
                            "Loaded verified reachable save from {path} (Region: {:?}).",
                            self.snapshot().loc
                        )),
                        Err(e) => CommandOutput::msg(format!("Rejected save file: {e}")),
                    },
                    Err(e) => CommandOutput::msg(format!("Failed to read save file: {e}")),
                }
            }
            "status" | "look" => CommandOutput::msg("Refreshed dungeon view."),
            "help" | "?" => CommandOutput::msg(
                "Commands: n/s/e/w (step tile), go <Entry|Courtyard|Shrine|Vault>, talk, pull, fight, puzzle, verify, save <path>, load <path>, quit",
            ),
            _ => CommandOutput::msg(format!("Unknown command '{input}'. Type `help` for commands.")),
        }
    }

    fn step_dir(&mut self, dir: Dir) -> CommandOutput {
        let snap = self.snapshot();
        match self.tilemap.step_avatar(&snap, self.player_pos, dir) {
            StepOutcome::Blocked(reason) => CommandOutput::msg(reason),
            StepOutcome::Moved {
                pos,
                entered_region: None,
            } => {
                self.player_pos = pos;
                CommandOutput::msg(format!("Stepped to ({}, {}) in {:?}.", pos.x, pos.y, snap.loc))
            }
            StepOutcome::Moved {
                pos,
                entered_region: Some(dest),
            } => {
                match self.runtime.move_to_with_host(dest, &mut self.host) {
                    Ok(_) => {
                        self.player_pos = pos;
                        let (lines, events) = self.host.drain_turn();
                        CommandOutput {
                            messages: vec![format!("Entered {dest:?} at ({}, {}).", pos.x, pos.y)],
                            lines,
                            events,
                            quit: false,
                        }
                    }
                    Err(e) => CommandOutput::msg(format!(
                        "Model-tilemap desync prevented! Tilemap allowed {dest:?}, runtime rejected: {e}"
                    )),
                }
            }
        }
    }

    fn move_to_region(&mut self, dest: Region) -> CommandOutput {
        let snap = self.snapshot();
        if snap.loc == dest {
            return CommandOutput::msg(format!("Already in {dest:?}."));
        }
        let tilemap_ok = self.tilemap.navmesh_edge_walkable(&snap, snap.loc, dest);
        if !tilemap_ok {
            return CommandOutput::msg(format!(
                "Tilemap blocks direct passage from {:?} to {dest:?}.",
                snap.loc
            ));
        }
        match self.runtime.move_to_with_host(dest, &mut self.host) {
            Ok(_) => {
                self.player_pos = DungeonTilemap::spawn_pos(dest);
                let (lines, events) = self.host.drain_turn();
                CommandOutput {
                    messages: vec![format!("Moved to {dest:?}.")],
                    lines,
                    events,
                    quit: false,
                }
            }
            Err(e) => CommandOutput::msg(format!("Move rejected by runtime: {e}")),
        }
    }

    pub fn run_script(&mut self, commands: &[&str]) -> Vec<CommandOutput> {
        let mut results = Vec::with_capacity(commands.len());
        for cmd in commands {
            let out = self.handle_command(cmd);
            let quit = out.quit;
            results.push(out);
            if quit {
                break;
            }
        }
        results
    }
}

impl Default for DungeonGame {
    fn default() -> Self {
        Self::new()
    }
}

fn parse_region(name: &str) -> Option<Region> {
    match name.to_ascii_lowercase().as_str() {
        "entry" => Some(Region::Entry),
        "courtyard" => Some(Region::Courtyard),
        "shrine" => Some(Region::Shrine),
        "vault" => Some(Region::Vault),
        _ => None,
    }
}
