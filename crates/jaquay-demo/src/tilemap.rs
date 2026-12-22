//! Real 2D ASCII tilemap and 4-neighbor BFS `NavMapEngine` for the playable dungeon demo.

use crate::dungeon::{Item, NavMapEngine, Region, StateSnapshot};
use std::collections::VecDeque;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Pos {
    pub x: usize,
    pub y: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Dir {
    North,
    South,
    East,
    West,
}

impl Dir {
    pub const ALL: [(Dir, isize, isize); 4] = [
        (Dir::North, 0, -1),
        (Dir::South, 0, 1),
        (Dir::East, 1, 0),
        (Dir::West, -1, 0),
    ];

    pub fn delta(self) -> (isize, isize) {
        match self {
            Dir::North => (0, -1),
            Dir::South => (0, 1),
            Dir::East => (1, 0),
            Dir::West => (-1, 0),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Tile {
    Wall,
    Floor(Region),
    Doorway,
    OneWay(Dir),
    VaultDoor,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StepOutcome {
    Moved { pos: Pos, entered_region: Option<Region> },
    Blocked(&'static str),
}

/// Faithful 2D ASCII tilemap for `examples/mini_jaquays/dungeon.jaq`:
/// - `E`: Entry floor      - `S`: Shrine floor
/// - `C`: Courtyard floor  - `V`: Vault floor
/// - `.`: Open doorway     - `v`: One-way drop ledge (Shrine -> Courtyard)
/// - `^`: One-way chute    - `D`: Dynamic Vault door (Courtyard <-> Vault)
/// - `#`: Solid wall
pub const DUNGEON_TILEMAP: &[&str] = &[
    "#####################",
    "#EEEEEEE#SSSSSSSSSSS#",
    "#EEEEEEE.SSSSSSSSSSS#",
    "#EEEEEEE#####v#######",
    "#EEEEEEE#CCCCCCCCCCC#",
    "#EEEEEEE.CCCCCCCCCCC#",
    "#EEEEEEE#CCCCCCCCCCC#",
    "###^#####CCCCCCCCCCC#",
    "#VVVVVVVDCCCCCCCCCCC#",
    "#VVVVVVV#CCCCCCCCCCC#",
    "#####################",
];

/// Interactive prop positions inside each room (visual markers on floor tiles).
pub const POS_SAGE: Pos = Pos { x: 11, y: 1 };
pub const POS_PUZZLE: Pos = Pos { x: 17, y: 2 };
pub const POS_LEVER: Pos = Pos { x: 17, y: 5 };
pub const POS_GUARD: Pos = Pos { x: 13, y: 8 };
pub const POS_KEEPER: Pos = Pos { x: 2, y: 9 };

#[derive(Debug, Clone)]
pub struct DungeonTilemap {
    width: usize,
    height: usize,
    tiles: Vec<Tile>,
    vault_door_stuck_closed: bool,
    vault_door_ignores_key: bool,
}

impl DungeonTilemap {
    pub fn from_ascii(rows: &[&str]) -> Self {
        let height = rows.len();
        let width = rows[0].len();
        let mut tiles = Vec::with_capacity(width * height);
        for row in rows {
            assert_eq!(row.len(), width, "tilemap rows must have uniform width");
            for ch in row.chars() {
                let tile = match ch {
                    '#' => Tile::Wall,
                    'E' => Tile::Floor(Region::Entry),
                    'S' => Tile::Floor(Region::Shrine),
                    'C' => Tile::Floor(Region::Courtyard),
                    'V' => Tile::Floor(Region::Vault),
                    '.' => Tile::Doorway,
                    'v' => Tile::OneWay(Dir::South),
                    '^' => Tile::OneWay(Dir::North),
                    '>' => Tile::OneWay(Dir::East),
                    '<' => Tile::OneWay(Dir::West),
                    'D' => Tile::VaultDoor,
                    other => panic!("unexpected tile char '{other}'"),
                };
                tiles.push(tile);
            }
        }
        Self {
            width,
            height,
            tiles,
            vault_door_stuck_closed: false,
            vault_door_ignores_key: false,
        }
    }

    pub fn faithful() -> Self {
        Self::from_ascii(DUNGEON_TILEMAP)
    }

    /// Deliberate engine-scripting bug mutant: Vault door stays locked even with all 3 seals.
    pub fn with_vault_door_stuck_closed(mut self) -> Self {
        self.vault_door_stuck_closed = true;
        self
    }

    /// Deliberate engine-scripting bug mutant: Vault door ignores `Key in inv`.
    pub fn with_vault_door_ignores_key(mut self) -> Self {
        self.vault_door_ignores_key = true;
        self
    }

    /// Deliberate map-geometry bug mutant: walls off the Shrine -> Courtyard drop ledge.
    pub fn with_walled_ledge(mut self) -> Self {
        let i = self.idx(13, 3);
        self.tiles[i] = Tile::Wall;
        self
    }

    pub fn spawn_pos(region: Region) -> Pos {
        match region {
            Region::Entry => Pos { x: 4, y: 2 },
            Region::Shrine => Pos { x: 13, y: 2 },
            Region::Courtyard => Pos { x: 13, y: 5 },
            Region::Vault => Pos { x: 4, y: 8 },
        }
    }

    pub fn idx(&self, x: usize, y: usize) -> usize {
        y * self.width + x
    }

    pub fn get(&self, x: usize, y: usize) -> Tile {
        self.tiles[self.idx(x, y)]
    }

    pub fn region_at(&self, pos: Pos) -> Option<Region> {
        match self.get(pos.x, pos.y) {
            Tile::Floor(r) => Some(r),
            _ => None,
        }
    }

    pub fn vault_door_open(&self, state: &StateSnapshot) -> bool {
        if self.vault_door_stuck_closed {
            return false;
        }
        let has_key = state.inv.contains(Item::Key.id() as u32);
        if self.vault_door_ignores_key {
            state.lever_pulled && !state.guard_alive
        } else {
            state.lever_pulled && !state.guard_alive && has_key
        }
    }

    fn offset(&self, pos: Pos, dir: Dir) -> Option<Pos> {
        let (dx, dy) = dir.delta();
        let nx = pos.x as isize + dx;
        let ny = pos.y as isize + dy;
        if nx < 0 || ny < 0 || nx >= self.width as isize || ny >= self.height as isize {
            return None;
        }
        Some(Pos {
            x: nx as usize,
            y: ny as usize,
        })
    }

    /// Steps the player avatar 1 tile in `dir` on the real 2D grid.
    /// Stepping onto a doorway, vault door, or one-way ledge/chute in a permitted direction
    /// carries the avatar across the threshold onto the destination room's floor tile.
    pub fn step_avatar(&self, state: &StateSnapshot, pos: Pos, dir: Dir) -> StepOutcome {
        let Some(next) = self.offset(pos, dir) else {
            return StepOutcome::Blocked("Dungeon boundary.");
        };
        let tile = self.get(next.x, next.y);
        match tile {
            Tile::Wall => StepOutcome::Blocked("Solid stone wall."),
            Tile::Floor(r) => StepOutcome::Moved {
                pos: next,
                entered_region: (r != state.loc).then_some(r),
            },
            Tile::Doorway => {
                let Some(land) = self.offset(next, dir) else {
                    return StepOutcome::Blocked("Doorway leads nowhere.");
                };
                match self.get(land.x, land.y) {
                    Tile::Floor(r) => StepOutcome::Moved {
                        pos: land,
                        entered_region: (r != state.loc).then_some(r),
                    },
                    _ => StepOutcome::Blocked("Doorway exit is blocked."),
                }
            }
            Tile::OneWay(only_dir) => {
                if dir != only_dir {
                    return StepOutcome::Blocked(match only_dir {
                        Dir::South => "One-way ledge: too steep to climb back up to the Shrine.",
                        Dir::North => "One-way escape chute: can only travel up from the Vault to Entry.",
                        _ => "One-way passage cannot be traversed in reverse.",
                    });
                }
                let Some(land) = self.offset(next, dir) else {
                    return StepOutcome::Blocked("Drop leads nowhere.");
                };
                match self.get(land.x, land.y) {
                    Tile::Floor(r) => StepOutcome::Moved {
                        pos: land,
                        entered_region: (r != state.loc).then_some(r),
                    },
                    _ => StepOutcome::Blocked("Landing tile is blocked."),
                }
            }
            Tile::VaultDoor => {
                if !self.vault_door_open(state) {
                    return StepOutcome::Blocked(
                        "The Vault Door is sealed (requires Courtyard lever, defeated Guard, and Rune Key).",
                    );
                }
                let Some(land) = self.offset(next, dir) else {
                    return StepOutcome::Blocked("Vault threshold leads nowhere.");
                };
                match self.get(land.x, land.y) {
                    Tile::Floor(r) => StepOutcome::Moved {
                        pos: land,
                        entered_region: (r != state.loc).then_some(r),
                    },
                    _ => StepOutcome::Blocked("Vault threshold is blocked."),
                }
            }
        }
    }

    /// Real 4-neighbor tile BFS checking direct reachability between `from` and `to`
    /// without crossing through any third region's floor tiles.
    pub fn can_walk_direct(&self, state: &StateSnapshot, from: Region, to: Region) -> bool {
        if from == to {
            return true;
        }
        let mut visited = vec![false; self.width * self.height];
        let mut queue = VecDeque::new();

        for y in 0..self.height {
            for x in 0..self.width {
                if self.get(x, y) == Tile::Floor(from) {
                    let i = self.idx(x, y);
                    visited[i] = true;
                    queue.push_back((x, y));
                }
            }
        }

        while let Some((x, y)) = queue.pop_front() {
            let cur_tile = self.get(x, y);
            for (dir, dx, dy) in Dir::ALL {
                if let Tile::OneWay(only_dir) = cur_tile
                    && dir != only_dir
                {
                    continue;
                }
                let nx = x as isize + dx;
                let ny = y as isize + dy;
                if nx < 0 || ny < 0 || nx >= self.width as isize || ny >= self.height as isize {
                    continue;
                }
                let (nx, ny) = (nx as usize, ny as usize);
                let next_idx = self.idx(nx, ny);
                if visited[next_idx] {
                    continue;
                }
                let next_tile = self.get(nx, ny);
                let step_allowed = match next_tile {
                    Tile::Wall => false,
                    Tile::Floor(r) if r == to => return true,
                    Tile::Floor(r) => r == from,
                    Tile::Doorway => true,
                    Tile::OneWay(only_dir) => dir == only_dir,
                    Tile::VaultDoor => self.vault_door_open(state),
                };
                if step_allowed {
                    visited[next_idx] = true;
                    queue.push_back((nx, ny));
                }
            }
        }
        false
    }

    /// Renders the live 2D ASCII dungeon with player `@`, dynamic Vault door, and interactive props.
    pub fn render(&self, state: &StateSnapshot, player: Pos) -> String {
        let has_key = state.inv.contains(Item::Key.id() as u32);
        let door_open = self.vault_door_open(state);
        let mut out = String::new();
        out.push_str("  [Entry]   [Shrine]\n");
        for y in 0..self.height {
            out.push_str("  ");
            for x in 0..self.width {
                let p = Pos { x, y };
                let ch = if p == player {
                    '@'
                } else if p == POS_SAGE {
                    'S'
                } else if p == POS_PUZZLE && !has_key {
                    'P'
                } else if p == POS_LEVER {
                    if state.lever_pulled { 'l' } else { 'L' }
                } else if p == POS_GUARD && state.guard_alive {
                    'G'
                } else if p == POS_KEEPER && !state.has_relic {
                    'K'
                } else {
                    match self.get(x, y) {
                        Tile::Wall => '#',
                        Tile::Floor(_) => ' ',
                        Tile::Doorway => '.',
                        Tile::OneWay(Dir::South) => 'v',
                        Tile::OneWay(Dir::North) => '^',
                        Tile::OneWay(Dir::East) => '>',
                        Tile::OneWay(Dir::West) => '<',
                        Tile::VaultDoor => {
                            if door_open { '_' } else { 'D' }
                        }
                    }
                };
                out.push(ch);
            }
            out.push('\n');
        }
        out.push_str("  [Vault]   [Courtyard]\n");
        out.push_str("  Legend: @ You  S Sage  P RunePuzzle  L/l Lever  G Guard  K Keeper  D/_ VaultDoor  v/^ One-way\n");
        out
    }
}

impl NavMapEngine for DungeonTilemap {
    fn navmesh_edge_walkable(&self, state: &StateSnapshot, from: Region, to: Region) -> bool {
        self.can_walk_direct(state, from, to)
    }
}
