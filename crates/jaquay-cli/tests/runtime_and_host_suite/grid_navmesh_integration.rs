// Real 2D Tilemap / Grid Pathfinder integration test against the generated Dafny-style host
// runtime (`examples/mini_jaquays/generated_dungeon.rs`).
//
// Unlike mock lookup-table navmeshes, `GridLevel` stores an actual 2D tile grid (walls, rooms,
// doorways, one-way drop ledges / chutes, and dynamic locked door tiles driven by `StateSnapshot`)
// and answers `NavMapEngine::navmesh_edge_walkable` via a genuine 4-neighbor tile BFS pathfinder.

mod generated_dungeon {
    include!("../../../../examples/mini_jaquays/generated_dungeon.rs");
}

use generated_dungeon::*;
use std::collections::VecDeque;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Dir {
    North,
    South,
    East,
    West,
}

impl Dir {
    const ALL: [(Dir, isize, isize); 4] = [
        (Dir::North, 0, -1),
        (Dir::South, 0, 1),
        (Dir::East, 1, 0),
        (Dir::West, -1, 0),
    ];
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Tile {
    Wall,
    Floor(Region),
    /// Neutral open doorway / hallway tile connecting adjacent rooms.
    Doorway,
    /// One-way drop ledge or chute: can only be entered and exited moving in `Dir`.
    OneWay(Dir),
    /// Dynamic Vault door collider controlled by `StateSnapshot`.
    VaultDoor,
}

/// Faithful 2D ASCII tilemap for `examples/mini_jaquays/dungeon.jaq`:
/// - `E`: Entry floor
/// - `S`: Shrine floor
/// - `C`: Courtyard floor
/// - `V`: Vault floor
/// - `.`: Open doorway
/// - `v`: One-way drop ledge (Shrine -> Courtyard, South only)
/// - `^`: One-way escape chute (Vault -> Entry, North only)
/// - `D`: Dynamic Vault door (Courtyard <-> Vault when `lever_pulled && !guard_alive && Key in inv`)
/// - `#`: Solid wall
const DUNGEON_TILEMAP: &[&str] = &[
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

#[derive(Debug, Clone)]
struct GridLevel {
    width: usize,
    height: usize,
    tiles: Vec<Tile>,
    /// Deliberate engine-scripting bug: forgot to disable the Vault door collider on unlock.
    vault_door_stuck_closed: bool,
    /// Deliberate engine-scripting bug: door trigger forgot to check `Key in inv`.
    vault_door_ignores_key: bool,
}

impl GridLevel {
    fn from_ascii(rows: &[&str]) -> Self {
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

    fn faithful_dungeon() -> Self {
        Self::from_ascii(DUNGEON_TILEMAP)
    }

    fn idx(&self, x: usize, y: usize) -> usize {
        y * self.width + x
    }

    fn get(&self, x: usize, y: usize) -> Tile {
        self.tiles[self.idx(x, y)]
    }

    fn set_tile(&mut self, x: usize, y: usize, tile: Tile) {
        let i = self.idx(x, y);
        self.tiles[i] = tile;
    }

    fn vault_door_open(&self, state: &StateSnapshot) -> bool {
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

    /// Real 4-neighbor tile BFS checking whether a player starting in `from` can walk directly
    /// into `to` without crossing through any third region's floor tiles.
    fn can_walk_direct(&self, state: &StateSnapshot, from: Region, to: Region) -> bool {
        if from == to {
            return true;
        }
        let mut visited = vec![false; self.width * self.height];
        let mut queue = VecDeque::new();

        // Seed BFS from every floor tile belonging to `from`.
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
                // Leaving a one-way ledge/chute is only permitted in its drop direction.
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
}

impl NavMapEngine for GridLevel {
    fn navmesh_edge_walkable(&self, state: &StateSnapshot, from: Region, to: Region) -> bool {
        self.can_walk_direct(state, from, to)
    }
}

#[test]
fn faithful_2d_tilemap_passes_all_122_reachable_states() {
    let grid = GridLevel::faithful_dungeon();
    let rt = GameRuntime::new();

    // Sanity-check one-way geometry in the initial state directly through the 2D BFS pathfinder.
    let init = rt.snapshot();
    assert!(grid.can_walk_direct(&init, Region::Entry, Region::Shrine));
    assert!(grid.can_walk_direct(&init, Region::Shrine, Region::Courtyard));
    assert!(!grid.can_walk_direct(&init, Region::Courtyard, Region::Shrine));
    assert!(grid.can_walk_direct(&init, Region::Vault, Region::Entry));
    assert!(!grid.can_walk_direct(&init, Region::Entry, Region::Vault));
    assert!(!grid.can_walk_direct(&init, Region::Courtyard, Region::Vault));

    // Exhaustively verify the real 2D grid pathfinder across ALL 122 reachable states!
    let coverage = rt
        .verify_navmap_all_reachable(&grid)
        .expect("faithful 2D tilemap must satisfy the verified NavMap in every reachable state");

    assert_eq!(coverage.states_explored, 78);
    assert!(coverage.configurations_checked > 1);
    assert_eq!(
        coverage.edge_queries,
        coverage.configurations_checked * Region::ALL.len() * (Region::ALL.len() - 1)
    );
    assert_eq!(
        coverage.gated_pairs,
        vec![
            (Region::Courtyard.id(), Region::Vault.id()),
            (Region::Vault.id(), Region::Courtyard.id()),
        ]
    );
}

#[test]
fn punching_1_tile_hole_in_vault_wall_is_caught_with_exact_witness() {
    let rt = GameRuntime::new();

    // Case 1: Punch a 1-tile hole in the Courtyard/Vault wall at (x=8, y=9), right below the locked door!
    let mut courtyard_leak = GridLevel::faithful_dungeon();
    assert_eq!(courtyard_leak.get(8, 9), Tile::Wall);
    courtyard_leak.set_tile(8, 9, Tile::Doorway);

    let errs = rt
        .verify_navmap_all_reachable(&courtyard_leak)
        .expect_err("1-tile hole in Courtyard/Vault wall must be caught");
    let bypass = errs
        .iter()
        .find(|e| e.starts_with("NavMap bypass: spec expects Courtyard -> Vault CLOSED"))
        .unwrap_or_else(|| panic!("expected Courtyard -> Vault bypass error, got: {errs:?}"));
    assert!(
        bypass.contains("first witness state #0") && bypass.contains("reached via: <initial state>"),
        "expected exact violating state + witness playtrace, got: {bypass}"
    );

    // Case 2: Punch a 1-tile hole in the Entry/Vault wall at (x=5, y=7) — completely undeclared edge!
    let mut entry_leak = GridLevel::faithful_dungeon();
    assert_eq!(entry_leak.get(5, 7), Tile::Wall);
    entry_leak.set_tile(5, 7, Tile::Doorway);

    let errs = rt
        .verify_navmap_all_reachable(&entry_leak)
        .expect_err("1-tile hole in Entry/Vault wall must be caught");
    let bypass = errs
        .iter()
        .find(|e| e.starts_with("NavMap bypass: spec expects Entry -> Vault CLOSED"))
        .unwrap_or_else(|| panic!("expected Entry -> Vault bypass error, got: {errs:?}"));
    assert!(bypass.contains("reached via:"), "missing witness playtrace: {bypass}");
}

#[test]
fn forgetting_to_open_vault_door_collider_on_unlock_is_caught() {
    let rt = GameRuntime::new();

    // Bug A: Level script never disables the Vault door collider even after all 3 seals open.
    let mut stuck_door = GridLevel::faithful_dungeon();
    stuck_door.vault_door_stuck_closed = true;

    // Note: in the initial state the bug is INVISIBLE (single-state check passes!)...
    assert!(
        rt.verify_navmap_contract(&stuck_door).is_ok(),
        "stuck closed vault door looks valid at the initial state"
    );
    // ...but exhaustive reachable-state verification catches it as soon as all 3 seals are opened!
    let errs = rt
        .verify_navmap_all_reachable(&stuck_door)
        .expect_err("stuck Vault door collider must be caught across reachable states");
    let mismatch = errs
        .iter()
        .find(|e| e.starts_with("NavMap mismatch: spec expects Courtyard -> Vault OPEN"))
        .unwrap_or_else(|| panic!("expected Courtyard -> Vault OPEN mismatch, got: {errs:?}"));
    assert!(
        mismatch.contains("lever_pulled=true")
            && mismatch.contains("guard_alive=false")
            && mismatch.contains("Key"),
        "expected exact unlocked violating state, got: {mismatch}"
    );
    assert!(
        mismatch.contains("reached via:")
            && mismatch.contains("PullLever")
            && mismatch.contains("FightGuard::Win")
            && mismatch.contains("SolveRunePuzzle::Solved"),
        "expected full witness playtrace unlocking the vault, got: {mismatch}"
    );

    // Bug B: Level script opens Vault door collider after lever + guard, forgetting `Key in inv`.
    let mut missing_key_check = GridLevel::faithful_dungeon();
    missing_key_check.vault_door_ignores_key = true;
    assert!(rt.verify_navmap_contract(&missing_key_check).is_ok());
    let errs = rt
        .verify_navmap_all_reachable(&missing_key_check)
        .expect_err("door opening without Key must be caught");
    let bypass = errs
        .iter()
        .find(|e| e.starts_with("NavMap bypass: spec expects Courtyard -> Vault CLOSED"))
        .unwrap_or_else(|| panic!("expected bypass when Key check is missing, got: {errs:?}"));
    assert!(
        bypass.contains("lever_pulled=true")
            && bypass.contains("guard_alive=false")
            && bypass.contains("inv={Torch}"),
        "expected violating state without Key, got: {bypass}"
    );
}

#[test]
fn breaking_one_way_ledge_direction_in_tilemap_is_caught() {
    let rt = GameRuntime::new();
    let mut broken_ledge = GridLevel::faithful_dungeon();
    assert_eq!(broken_ledge.get(13, 3), Tile::OneWay(Dir::South));
    // Designer accidentally paints normal walkable floor instead of a one-way drop ledge.
    broken_ledge.set_tile(13, 3, Tile::Doorway);

    let errs = rt
        .verify_navmap_all_reachable(&broken_ledge)
        .expect_err("bidirectional ledge must be caught as Courtyard -> Shrine bypass");
    assert!(
        errs.iter()
            .any(|e| e.starts_with("NavMap bypass: spec expects Courtyard -> Shrine CLOSED")),
        "unexpected diagnostics: {errs:?}"
    );
}
