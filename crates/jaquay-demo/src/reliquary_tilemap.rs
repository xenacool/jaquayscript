//! 7-region 2D ASCII tilemap and 4-neighbor BFS `NavMapEngine` for The Sunken Reliquary.

use crate::reliquary::{Lever, NavMapEngine, Region, Relic, StateSnapshot};
use crate::tilemap::{Dir, Pos};
use std::collections::VecDeque;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReliquaryTile {
    Wall,
    Floor(Region),
    Doorway,
    OneWay(Dir),
    PortcullisDoor,
    WardenDoor,
    StealthDoor,
    LiftDoor,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReliquaryStepOutcome {
    Moved {
        pos: Pos,
        entered_region: Option<Region>,
    },
    Blocked(&'static str),
}

/// Faithful 37×12 2D ASCII tilemap for `examples/sunken_reliquary/reliquary.jaq`:
/// - `G`: Gate        - `H`: Shrine       - `A`: Atrium (hub)   - `M`: Armory
/// - `R`: Scriptorium - `X`: Sanctum      - `C`: Catacomb
/// - `.`: Open doorway
/// - `P`: Portcullis (`Armory <-> Catacomb`, gated by `levers[Portcullis]`)
/// - `^`: One-way escape chute (`Catacomb -> Atrium`)
/// - `W`: Warden seal (`Catacomb <-> Sanctum`, gated by `!warden_alive`)
/// - `K`: Stealth/scholar seal (`Scriptorium <-> Sanctum`, gated by `SkeletonKey && chimes_tuned`)
/// - `L`: Sanctum lift (`Sanctum <-> Atrium`, gated by `levers[SanctumLift]`)
pub const RELIQUARY_TILEMAP: &[&str] = &[
    "#####################################",
    "############GGGGGGGGGG###############",
    "############GGGGGGGGGG###############",
    "################.####################",
    "#HHHHHH#AAAAAAAAAAAAAAAAAAA#MMMMMMMM#",
    "#HHHHHH.AAAAAAAAAAAAAAAAAAA.MMMMMMMM#",
    "#HHHHHH#AAAAAAAAAAAAAAAAAAA#MMMMMMMM#",
    "##########.#######L######^######P####",
    "#RRRRRRRRRRRR#XXXXXXXXX#CCCCCCCCCCCC#",
    "#RRRRRRRRRRRRKXXXXXXXXXWCCCCCCCCCCCC#",
    "#RRRRRRRRRRRR#XXXXXXXXX#CCCCCCCCCCCC#",
    "#####################################",
];

/// Interactive prop markers on room floor tiles.
pub const POS_URN: Pos = Pos { x: 14, y: 5 };
pub const POS_CURATOR: Pos = Pos { x: 20, y: 5 };
pub const POS_SHRINE_ALTAR: Pos = Pos { x: 3, y: 5 };
pub const POS_CACHE: Pos = Pos { x: 30, y: 4 };
pub const POS_PORTCULLIS_LEVER: Pos = Pos { x: 33, y: 6 };
pub const POS_WARDEN: Pos = Pos { x: 28, y: 9 };
pub const POS_CHIMES: Pos = Pos { x: 5, y: 9 };
pub const POS_CROWN: Pos = Pos { x: 18, y: 9 };
pub const POS_LIFT_LEVER: Pos = Pos { x: 18, y: 8 };

#[derive(Debug, Clone)]
pub struct ReliquaryTilemap {
    width: usize,
    height: usize,
    tiles: Vec<ReliquaryTile>,
    portcullis_stuck_closed: bool,
    stealth_door_ignores_chimes: bool,
}

impl ReliquaryTilemap {
    pub fn from_ascii(rows: &[&str]) -> Self {
        let height = rows.len();
        let width = rows[0].len();
        let mut tiles = Vec::with_capacity(width * height);
        for row in rows {
            assert_eq!(row.len(), width, "tilemap rows must have uniform width");
            for ch in row.chars() {
                let tile = match ch {
                    '#' => ReliquaryTile::Wall,
                    'G' => ReliquaryTile::Floor(Region::Gate),
                    'A' => ReliquaryTile::Floor(Region::Atrium),
                    'M' => ReliquaryTile::Floor(Region::Armory),
                    'C' => ReliquaryTile::Floor(Region::Catacomb),
                    'H' => ReliquaryTile::Floor(Region::Shrine),
                    'R' => ReliquaryTile::Floor(Region::Scriptorium),
                    'X' => ReliquaryTile::Floor(Region::Sanctum),
                    '.' => ReliquaryTile::Doorway,
                    '^' => ReliquaryTile::OneWay(Dir::North),
                    'v' => ReliquaryTile::OneWay(Dir::South),
                    '>' => ReliquaryTile::OneWay(Dir::East),
                    '<' => ReliquaryTile::OneWay(Dir::West),
                    'P' => ReliquaryTile::PortcullisDoor,
                    'W' => ReliquaryTile::WardenDoor,
                    'K' => ReliquaryTile::StealthDoor,
                    'L' => ReliquaryTile::LiftDoor,
                    other => panic!("unexpected reliquary tile '{other}'"),
                };
                tiles.push(tile);
            }
        }
        Self {
            width,
            height,
            tiles,
            portcullis_stuck_closed: false,
            stealth_door_ignores_chimes: false,
        }
    }

    pub fn faithful() -> Self {
        Self::from_ascii(RELIQUARY_TILEMAP)
    }

    /// Deliberate engine-scripting bug mutant: Portcullis never opens when lever is pulled.
    pub fn with_portcullis_stuck_closed(mut self) -> Self {
        self.portcullis_stuck_closed = true;
        self
    }

    /// Deliberate engine-scripting bug mutant: Stealth door opens with only SkeletonKey (ignoring chimes).
    pub fn with_stealth_door_ignoring_chimes(mut self) -> Self {
        self.stealth_door_ignores_chimes = true;
        self
    }

    /// Deliberate geometry bug mutant: walls off the Catacomb -> Atrium one-way escape chute.
    pub fn with_walled_chute(mut self) -> Self {
        let i = self.idx(25, 7);
        self.tiles[i] = ReliquaryTile::Wall;
        self
    }

    pub fn spawn_pos(region: Region) -> Pos {
        match region {
            Region::Gate => Pos { x: 16, y: 2 },
            Region::Atrium => Pos { x: 16, y: 5 },
            Region::Armory => Pos { x: 31, y: 5 },
            Region::Catacomb => Pos { x: 30, y: 9 },
            Region::Shrine => Pos { x: 4, y: 5 },
            Region::Scriptorium => Pos { x: 8, y: 9 },
            Region::Sanctum => Pos { x: 18, y: 10 },
        }
    }

    #[inline]
    fn idx(&self, x: usize, y: usize) -> usize {
        y * self.width + x
    }

    #[inline]
    fn get(&self, x: usize, y: usize) -> ReliquaryTile {
        self.tiles[self.idx(x, y)]
    }

    fn offset(&self, p: Pos, dir: Dir) -> Option<Pos> {
        let (dx, dy) = dir.delta();
        let nx = p.x as isize + dx;
        let ny = p.y as isize + dy;
        if nx < 0 || ny < 0 || nx >= self.width as isize || ny >= self.height as isize {
            None
        } else {
            Some(Pos {
                x: nx as usize,
                y: ny as usize,
            })
        }
    }

    pub fn region_at(&self, p: Pos) -> Option<Region> {
        match self.get(p.x, p.y) {
            ReliquaryTile::Floor(r) => Some(r),
            _ => None,
        }
    }

    pub fn portcullis_open(&self, s: &StateSnapshot) -> bool {
        !self.portcullis_stuck_closed && s.levers[Lever::Portcullis.id() as usize]
    }

    pub fn warden_door_open(&self, s: &StateSnapshot) -> bool {
        !s.warden_alive
    }

    pub fn stealth_door_open(&self, s: &StateSnapshot) -> bool {
        let has_key = s.drawn_relics.contains(Relic::SkeletonKey.id() as u32);
        if self.stealth_door_ignores_chimes {
            has_key
        } else {
            has_key && s.chimes_tuned
        }
    }

    pub fn lift_open(&self, s: &StateSnapshot) -> bool {
        s.levers[Lever::SanctumLift.id() as usize]
    }

    pub fn try_step(&self, state: &StateSnapshot, from: Pos, dir: Dir) -> ReliquaryStepOutcome {
        let Some(next) = self.offset(from, dir) else {
            return ReliquaryStepOutcome::Blocked("Reliquary boundary.");
        };
        let pass_through = |land_dir: Dir| -> ReliquaryStepOutcome {
            let Some(land) = self.offset(next, land_dir) else {
                return ReliquaryStepOutcome::Blocked("Passage leads nowhere.");
            };
            match self.get(land.x, land.y) {
                ReliquaryTile::Floor(r) => ReliquaryStepOutcome::Moved {
                    pos: land,
                    entered_region: (r != state.loc).then_some(r),
                },
                _ => ReliquaryStepOutcome::Blocked("Passage exit is blocked."),
            }
        };

        match self.get(next.x, next.y) {
            ReliquaryTile::Wall => ReliquaryStepOutcome::Blocked("Solid stone wall."),
            ReliquaryTile::Floor(r) => ReliquaryStepOutcome::Moved {
                pos: next,
                entered_region: (r != state.loc).then_some(r),
            },
            ReliquaryTile::Doorway => pass_through(dir),
            ReliquaryTile::OneWay(only_dir) => {
                if dir != only_dir {
                    return ReliquaryStepOutcome::Blocked(
                        "One-way escape chute: can only climb North from Catacomb to Atrium.",
                    );
                }
                pass_through(dir)
            }
            ReliquaryTile::PortcullisDoor => {
                if !self.portcullis_open(state) {
                    return ReliquaryStepOutcome::Blocked(
                        "Portcullis is closed (pull the Armory Portcullis lever).",
                    );
                }
                pass_through(dir)
            }
            ReliquaryTile::WardenDoor => {
                if !self.warden_door_open(state) {
                    return ReliquaryStepOutcome::Blocked(
                        "The Stone Warden blocks the Catacomb gate into the Sanctum.",
                    );
                }
                pass_through(dir)
            }
            ReliquaryTile::StealthDoor => {
                if !self.stealth_door_open(state) {
                    return ReliquaryStepOutcome::Blocked(
                        "The Scriptorium secret seal requires the SkeletonKey and tuned chimes.",
                    );
                }
                pass_through(dir)
            }
            ReliquaryTile::LiftDoor => {
                if !self.lift_open(state) {
                    return ReliquaryStepOutcome::Blocked(
                        "The Sanctum Lift is inactive (pull the SanctumLift lever inside Sanctum).",
                    );
                }
                pass_through(dir)
            }
        }
    }

    /// Real 4-neighbor tile BFS checking direct walkability from `from` to `to` without
    /// transiting through any third region.
    pub fn can_walk_direct(&self, state: &StateSnapshot, from: Region, to: Region) -> bool {
        if from == to {
            return true;
        }
        let mut visited = vec![false; self.width * self.height];
        let mut queue = VecDeque::new();
        let start = Self::spawn_pos(from);
        let sidx = self.idx(start.x, start.y);
        visited[sidx] = true;
        queue.push_back(start);

        while let Some(cur) = queue.pop_front() {
            for (dir, _, _) in Dir::ALL {
                let Some(next) = self.offset(cur, dir) else {
                    continue;
                };
                match self.get(next.x, next.y) {
                    ReliquaryTile::Wall => continue,
                    ReliquaryTile::Floor(r) => {
                        if r == to {
                            return true;
                        }
                        if r != from {
                            continue;
                        }
                        let ni = self.idx(next.x, next.y);
                        if !visited[ni] {
                            visited[ni] = true;
                            queue.push_back(next);
                        }
                    }
                    ReliquaryTile::Doorway => {
                        if self.step_lands_in(next, dir, to) {
                            return true;
                        }
                    }
                    ReliquaryTile::OneWay(only_dir) => {
                        if dir == only_dir && self.step_lands_in(next, dir, to) {
                            return true;
                        }
                    }
                    ReliquaryTile::PortcullisDoor => {
                        if self.portcullis_open(state) && self.step_lands_in(next, dir, to) {
                            return true;
                        }
                    }
                    ReliquaryTile::WardenDoor => {
                        if self.warden_door_open(state) && self.step_lands_in(next, dir, to) {
                            return true;
                        }
                    }
                    ReliquaryTile::StealthDoor => {
                        if self.stealth_door_open(state) && self.step_lands_in(next, dir, to) {
                            return true;
                        }
                    }
                    ReliquaryTile::LiftDoor => {
                        if self.lift_open(state) && self.step_lands_in(next, dir, to) {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    fn step_lands_in(&self, gate: Pos, dir: Dir, target: Region) -> bool {
        let Some(land) = self.offset(gate, dir) else {
            return false;
        };
        matches!(self.get(land.x, land.y), ReliquaryTile::Floor(r) if r == target)
    }

    pub fn render(&self, state: &StateSnapshot, player: Pos) -> String {
        let mut out = String::new();
        for y in 0..self.height {
            out.push_str("  ");
            for x in 0..self.width {
                let p = Pos { x, y };
                let ch = if p == player {
                    '@'
                } else if p == POS_URN && !state.relic_urn.is_empty() {
                    'U'
                } else if p == POS_CURATOR {
                    'N'
                } else if p == POS_SHRINE_ALTAR {
                    '+'
                } else if p == POS_CACHE && !state.cache_exhausted {
                    'B'
                } else if p == POS_PORTCULLIS_LEVER {
                    if state.levers[Lever::Portcullis.id() as usize] { '/' } else { '!' }
                } else if p == POS_WARDEN && state.warden_alive {
                    'G'
                } else if p == POS_CHIMES {
                    if state.chimes_tuned { '*' } else { '?' }
                } else if p == POS_CROWN && !state.has_crown {
                    'C'
                } else if p == POS_LIFT_LEVER {
                    if state.levers[Lever::SanctumLift.id() as usize] { '/' } else { '!' }
                } else {
                    match self.get(x, y) {
                        ReliquaryTile::Wall => '#',
                        ReliquaryTile::Floor(_) => ' ',
                        ReliquaryTile::Doorway => '.',
                        ReliquaryTile::OneWay(Dir::North) => '^',
                        ReliquaryTile::OneWay(Dir::South) => 'v',
                        ReliquaryTile::OneWay(Dir::East) => '>',
                        ReliquaryTile::OneWay(Dir::West) => '<',
                        ReliquaryTile::PortcullisDoor => {
                            if self.portcullis_open(state) { '.' } else { 'P' }
                        }
                        ReliquaryTile::WardenDoor => {
                            if self.warden_door_open(state) { '.' } else { 'W' }
                        }
                        ReliquaryTile::StealthDoor => {
                            if self.stealth_door_open(state) { '.' } else { 'K' }
                        }
                        ReliquaryTile::LiftDoor => {
                            if self.lift_open(state) { '.' } else { 'L' }
                        }
                    }
                };
                out.push(ch);
            }
            out.push('\n');
        }
        out.push_str("  Legend: @ You | U Urn | N Curator | + Shrine | B Cache | !/ Lever | G Warden | ?* Chimes | C Crown | ^ Chute | P/W/K/L Sealed Gates\n");
        out
    }
}

impl NavMapEngine for ReliquaryTilemap {
    fn navmesh_edge_walkable(&self, state: &StateSnapshot, from: Region, to: Region) -> bool {
        self.can_walk_direct(state, from, to)
    }
}
