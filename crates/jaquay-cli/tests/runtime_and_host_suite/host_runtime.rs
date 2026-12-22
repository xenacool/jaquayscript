// Host-runtime integration tests for the Dafny-style generated modules:
// SaveState round-trip + tamper rejection, GameHost dispatch, and exhaustive NavMap verification.

mod tower {
    include!("../../../../examples/clockwork_tower/generated_tower.rs");
}
mod dungeon {
    include!("../../../../examples/mini_jaquays/generated_dungeon.rs");
}

use jaquay_checker::{CheckConfig, check_program};
use jaquay_codegen::generate_rust_module;
use jaquay_ir::{CompiledProgram, EmittedLine, compile_program};
use jaquay_lang::parse_program;
use serde_json::Value as Json;

const TOWER_SRC: &str = include_str!("../../../../examples/clockwork_tower/tower.jaq");
const DUNGEON_SRC: &str = include_str!("../../../../examples/mini_jaquays/dungeon.jaq");

fn compile(src: &str) -> CompiledProgram {
    compile_program(&parse_program(src).expect("parses")).expect("compiles")
}

fn reseal(json: &str) -> String {
    jaquay_codegen::runtime_core::reseal_save_json(json).expect("reseal")
}

fn edit_save(json: &str, f: impl FnOnce(&mut Json)) -> String {
    let mut v: Json = serde_json::from_str(json).unwrap();
    f(&mut v);
    serde_json::to_string_pretty(&v).unwrap()
}

/// Plays the tower up to the depth-2 detour choice inside ClockmakerLegend.
fn tower_mid_nested_detour() -> tower::GameRuntime {
    use tower::*;
    let mut rt = GameRuntime::new();
    rt.move_to(Region::Atrium).unwrap();
    rt.move_to(Region::Workshop).unwrap();
    rt.perform(WorldAction::TakeBrassGear).unwrap();
    rt.talk(DialogueNodeId::Tinker).unwrap();
    let ask = rt
        .available_choices()
        .into_iter()
        .find(|(_, l)| l.starts_with("Ask for a spare gear"))
        .unwrap();
    rt.choose(ask.0).unwrap();
    assert!(rt.snapshot().in_dialogue, "paused at ClockmakerLegend choice");
    rt
}

#[test]
fn generated_tower_module_matches_source_with_zero_drift() {
    let fresh = generate_rust_module(&compile(TOWER_SRC));
    let committed = include_str!("../../../../examples/clockwork_tower/generated_tower.rs");
    assert_eq!(fresh, committed, "generated_tower.rs drifted from examples/clockwork_tower/tower.jaq");
}

// -------------------------------------------------------------------------------------------
// SaveState
// -------------------------------------------------------------------------------------------

#[test]
fn save_state_roundtrip_is_deterministic_including_nested_detour_stack() {
    let rt = tower_mid_nested_detour();
    let save = rt.save_json();
    assert_eq!(save, rt.save_json(), "save must be deterministic");
    let v: Json = serde_json::from_str(&save).unwrap();
    let stack = v["dialogue"]["detour_stack"].as_array().unwrap();
    assert_eq!(stack.len(), 2, "Tinker -> TowerLore -> ClockmakerLegend");
    assert_eq!(stack[0]["node"], "Tinker");
    assert_eq!(stack[1]["node"], "TowerLore");
    assert_eq!(v["dialogue"]["node"], "ClockmakerLegend");

    let restored = tower::GameRuntime::from_save_json(&save).expect("valid save loads");
    assert_eq!(restored.world_state(), rt.world_state());
    assert_eq!(restored.save_json(), save, "load -> save is the identity on bytes");

    // Continuing after load behaves identically to continuing the original.
    let mut a = rt;
    let mut b = restored;
    let ra = a.choose(0).unwrap();
    let rb = b.choose(0).unwrap();
    assert_eq!(ra.lines, rb.lines);
    assert_eq!(ra.events, rb.events);
    assert_eq!(a.world_state(), b.world_state());
    assert!(a.snapshot().gears.contains(tower::Gear::Copper.id() as u32));
}

#[test]
fn every_reachable_dungeon_state_roundtrips() {
    let prog = compile(DUNGEON_SRC);
    let ex = jaquay_codegen::runtime_core::Exploration::explore(&prog, 100_000);
    assert!(!ex.is_truncated());
    ex.for_each_state(|_, st| {
        let json = jaquay_codegen::runtime_core::save_state_json(&prog, st);
        let back = jaquay_codegen::runtime_core::load_state_json(&prog, &json).unwrap();
        assert_eq!(&back, st);
    });
}

#[test]
fn tampered_and_corrupted_saves_are_rejected_fail_closed() {
    let mut rt = tower_mid_nested_detour();
    let good = rt.save_json();
    let before = rt.world_state().clone();

    let cases: Vec<(&str, String, &str)> = vec![
        ("not json", "{ definitely not json".into(), "not valid JSON"),
        ("truncated", good[..good.len() / 2].to_string(), "not valid JSON"),
        ("checksum (value edited, not resealed)", good.replace("\"oil\": 1", "\"oil\": 2"), "checksum"),
        (
            "int out of range",
            reseal(&good.replace("\"oil\": 1", "\"oil\": 9")),
            "outside int[0..3]",
        ),
        (
            "unknown region",
            reseal(&good.replace("\"loc\": \"Workshop\"", "\"loc\": \"Moon\"")),
            "not a declared region",
        ),
        (
            "unknown enum variant in set",
            reseal(&edit_save(&good, |v| v["vars"]["gears"] = serde_json::json!(["Brass", "Gold"]))),
            "not a valid variant",
        ),
        (
            "duplicate set element",
            reseal(&edit_save(&good, |v| v["vars"]["gears"] = serde_json::json!(["Brass", "Brass"]))),
            "duplicate set element",
        ),
        (
            "missing variable",
            reseal(&edit_save(&good, |v| {
                v["vars"].as_object_mut().unwrap().remove("oil");
            })),
            "expected exactly 9 state variables",
        ),
        (
            "extra variable",
            reseal(&edit_save(&good, |v| v["vars"]["god_mode"] = Json::Bool(true))),
            "expected exactly 9 state variables",
        ),
        (
            "map missing a key (maps are total)",
            reseal(&edit_save(&good, |v| {
                v["vars"]["levers"].as_object_mut().unwrap().remove("Lift");
            })),
            "total map is missing key 'Lift'",
        ),
        (
            "map with unknown key",
            reseal(&edit_save(&good, |v| v["vars"]["levers"]["Trapdoor"] = Json::Bool(true))),
            "not a valid map key",
        ),
        (
            "map entry of wrong type",
            reseal(&edit_save(&good, |v| v["vars"]["levers"]["Stair"] = serde_json::json!("yes"))),
            "levers[Stair]: expected a boolean",
        ),
        (
            "declared invariant violated (Lift lever without wound clock)",
            reseal(&edit_save(&good, |v| v["vars"]["levers"]["Lift"] = Json::Bool(true))),
            "violates declared invariant 'LiftNeedsClock'",
        ),
        (
            "wrong type",
            reseal(&edit_save(&good, |v| v["vars"]["bell_rung"] = serde_json::json!(1))),
            "expected a boolean",
        ),
        (
            "unknown top-level field",
            reseal(&edit_save(&good, |v| v["cheats"] = Json::Bool(true))),
            "unknown field 'cheats'",
        ),
        (
            "detour frame not a <<detour>> return site",
            reseal(&edit_save(&good, |v| v["dialogue"]["detour_stack"][1]["pc"] = serde_json::json!(0))),
            "not the return point of any <<detour>>",
        ),
        (
            "detour stack deeper than 4",
            reseal(&edit_save(&good, |v| {
                let f = v["dialogue"]["detour_stack"][0].clone();
                v["dialogue"]["detour_stack"] = Json::Array(vec![f; 5]);
            })),
            "exceed the static bound 4",
        ),
        (
            "unknown detour node",
            reseal(&edit_save(&good, |v| v["dialogue"]["detour_stack"][0]["node"] = serde_json::json!("Ghost"))),
            "not a declared dialogue node",
        ),
        (
            "dialogue paused at a non-choice pc",
            reseal(&edit_save(&good, |v| v["dialogue"]["pc"] = serde_json::json!(0))),
            "not a choice point",
        ),
        (
            "once-choice index out of range",
            reseal(&edit_save(&good, |v| v["once_choices"] = serde_json::json!([0, 63]))),
            "outside the",
        ),
        (
            "declared invariant violated (Belfry without wound clock)",
            reseal(&edit_save(&good, |v| {
                v["vars"]["loc"] = serde_json::json!("Belfry");
                v["dialogue"] = Json::Null;
            })),
            "violates declared invariant 'BelfryNeedsWoundClock'",
        ),
        (
            "save from a different program",
            dungeon::GameRuntime::new().save_json(),
            "different JaquayScript program",
        ),
    ];

    for (what, bad, expect) in cases {
        let err = rt.load_json(&bad).expect_err(what);
        let msg = err.to_string();
        assert!(msg.contains(expect), "{what}: unexpected error '{msg}'");
        assert_eq!(rt.world_state(), &before, "{what}: failed load must not mutate state");
    }
    rt.load_json(&good).expect("pristine save still loads");
}

#[test]
fn reachable_only_load_rejects_well_formed_but_unreachable_states() {
    let mut rt = dungeon::GameRuntime::new();
    let good = rt.save_json();
    // Relic claimed but lever never pulled: well-typed, satisfies every declared invariant, but
    // impossible in the verified game.
    let forged = reseal(&edit_save(&good, |v| v["vars"]["has_relic"] = Json::Bool(true)));
    rt.load_json(&forged).expect("structurally valid forged save passes load_json");
    let mut strict = dungeon::GameRuntime::new();
    let err = strict.load_json_reachable(&forged, 100_000).unwrap_err();
    assert_eq!(err, jaquay_ir::RuntimeError::UnreachableState);
    assert!(err.to_string().contains("unreachable"), "{err}");
    strict.load_json_reachable(&good, 100_000).expect("initial state is reachable");
}

// -------------------------------------------------------------------------------------------
// GameHost dispatch
// -------------------------------------------------------------------------------------------

#[derive(Default)]
struct RecordingHost {
    log: Vec<String>,
    bell_rings: u32,
}

impl tower::GameHost for RecordingHost {
    fn on_event(&mut self, event: tower::GameEvent) {
        use tower::GameEvent::*;
        // Exhaustive match: adding an `emit` to tower.jaq breaks this build until handled.
        let tag = match event {
            BellRung => {
                self.bell_rings += 1;
                "audio:bell"
            }
            ClockJammed => "anim:jam",
            ClockWound => "anim:wind",
            GearCollected => "ui:gear",
            LeverPulled => "anim:lever",
            OilFound => "ui:oil",
            SentryDamaged => "fx:sparks",
            SentryDisabled => "fx:sentry_down",
        };
        self.log.push(format!("event:{event:?}:{tag}"));
    }

    fn on_line(&mut self, line: &EmittedLine) {
        self.log.push(format!("line:{}", line.line_id.as_deref().unwrap_or("?")));
    }
}

#[test]
fn game_host_receives_every_line_and_event_in_order() {
    use tower::*;
    let mut rt = GameRuntime::new();
    let mut host = RecordingHost::default();

    rt.move_to_with_host(Region::Atrium, &mut host).unwrap();
    rt.move_to_with_host(Region::Workshop, &mut host).unwrap();
    rt.perform_with_host(WorldAction::PullLever(Lever::Stair), &mut host).unwrap();
    assert!(
        rt.perform(WorldAction::PullLever(Lever::Lift)).is_err(),
        "Lift lever lives in the Belfry and needs the wound clock"
    );
    assert!(rt.perform(WorldAction::PullLever(Lever::Stair)).is_err(), "already pulled");
    assert_eq!(rt.snapshot().levers, [true, false]);
    rt.perform_with_host(WorldAction::TakeBrassGear, &mut host).unwrap();
    rt.talk_with_host(DialogueNodeId::Tinker, &mut host).unwrap();
    rt.choose_with_host(1, &mut host).unwrap(); // Ask about the tower -> nested detours
    rt.choose_with_host(1, &mut host).unwrap(); // Nod politely (inside ClockmakerLegend)
    assert!(!rt.snapshot().in_dialogue);

    // Sentry route: two wins disable it.
    rt.move_to_with_host(Region::Atrium, &mut host).unwrap();
    rt.move_to_with_host(Region::Gallery, &mut host).unwrap();
    rt.perform_with_host(WorldAction::FightSentry(CombatOutcome::Win), &mut host).unwrap();
    rt.perform_with_host(WorldAction::FightSentry(CombatOutcome::Win), &mut host).unwrap();
    rt.move_to_with_host(Region::Library, &mut host).unwrap();
    rt.talk_with_host(DialogueNodeId::Librarian, &mut host).unwrap();
    rt.choose_with_host(0, &mut host).unwrap();
    rt.choose_with_host(0, &mut host).unwrap();
    rt.move_to_with_host(Region::Clockworks, &mut host).unwrap();
    rt.perform_with_host(WorldAction::WindClock(PuzzleOutcome::Jammed), &mut host).unwrap();
    rt.perform_with_host(WorldAction::WindClock(PuzzleOutcome::Solved), &mut host).unwrap();
    rt.move_to_with_host(Region::Belfry, &mut host).unwrap();
    rt.perform_with_host(WorldAction::RingBell, &mut host).unwrap();
    rt.perform_with_host(WorldAction::PullLever(Lever::Lift), &mut host).unwrap();
    rt.move_to_with_host(Region::Atrium, &mut host).unwrap();

    assert_eq!(host.bell_rings, 1);
    assert_eq!(rt.snapshot().levers, [true, true]);
    assert!(rt.snapshot().bell_rung);
    let expected = [
        "event:LeverPulled:anim:lever",
        "event:GearCollected:ui:gear",
        "line:tinker_01",
        "line:lore_01",
        "line:lore_02",
        "line:lore_04",
        "event:SentryDamaged:fx:sparks",
        "event:SentryDisabled:fx:sentry_down",
        "line:lib_01",
        "line:lib_02",
        "line:lib_03",
        "event:GearCollected:ui:gear",
        "event:ClockJammed:anim:jam",
        "event:ClockWound:anim:wind",
        "event:BellRung:audio:bell",
        "event:LeverPulled:anim:lever",
    ];
    assert_eq!(host.log, expected);

    // Rejected steps dispatch nothing.
    let before = host.log.len();
    assert!(rt.perform_with_host(WorldAction::RingBell, &mut host).is_err());
    assert!(rt.talk_with_host(DialogueNodeId::Librarian, &mut host).is_err());
    assert_eq!(host.log.len(), before);
}

// -------------------------------------------------------------------------------------------
// Exhaustive NavMap verification across every reachable state
// -------------------------------------------------------------------------------------------

#[derive(Default)]
struct TowerNavMesh {
    lift_always_open: bool,
    dumbwaiter_one_way: bool,
    library_door_opens_after_first_hit: bool,
}

impl tower::NavMapEngine for TowerNavMesh {
    fn navmesh_edge_walkable(&self, s: &tower::StateSnapshot, from: tower::Region, to: tower::Region) -> bool {
        use tower::Region::*;
        let has = |g: tower::Gear| s.gears.contains(g.id() as u32);
        let lever = |l: tower::Lever| s.levers[l.id() as usize];
        let library_door = if self.library_door_opens_after_first_hit {
            s.sentry_hp < 2
        } else {
            !s.sentry_active
        };
        match (from, to) {
            (Gate, Atrium) | (Atrium, Gate) | (Atrium, Workshop) | (Workshop, Atrium) => true,
            (Atrium, Gallery) | (Gallery, Atrium) => lever(tower::Lever::Stair),
            (Gallery, Library) | (Library, Gallery) => library_door,
            (Workshop, Library) => has(tower::Gear::Copper),
            (Library, Workshop) => has(tower::Gear::Copper) && !self.dumbwaiter_one_way,
            (Library, Clockworks) | (Clockworks, Library) | (Clockworks, Gallery) => true,
            (Clockworks, Belfry) | (Belfry, Clockworks) => s.clock_wound,
            (Belfry, Atrium) | (Atrium, Belfry) => lever(tower::Lever::Lift) || self.lift_always_open,
            _ => false,
        }
    }
}

#[test]
fn exhaustive_navmap_verification_passes_for_faithful_navmesh() {
    let cov = tower::verify_navmap_all_reachable(&TowerNavMesh::default()).expect("faithful navmesh");
    let report = check_program(&compile(TOWER_SRC), CheckConfig::default());
    assert_eq!(
        cov.states_explored, report.states_explored,
        "navmap verifier and model checker explore the identical reachable state space (I1)"
    );
    assert!(cov.configurations_checked > 1);
    assert_eq!(cov.edge_queries, cov.configurations_checked * 7 * 6);
    let name = |(a, b): (u16, u16)| {
        format!(
            "{:?}->{:?}",
            tower::Region::from_id(a).unwrap(),
            tower::Region::from_id(b).unwrap()
        )
    };
    let gated: Vec<String> = cov.gated_pairs.iter().copied().map(name).collect();
    for g in ["Atrium->Gallery", "Gallery->Library", "Workshop->Library", "Clockworks->Belfry", "Belfry->Atrium"] {
        assert!(gated.contains(&g.to_string()), "{g} should be gated: {gated:?}");
    }
    assert!(!gated.contains(&"Gate->Atrium".to_string()));
}

#[test]
fn exhaustive_navmap_verification_catches_bypass_and_blocked_edges() {
    let errs = tower::verify_navmap_all_reachable(&TowerNavMesh {
        lift_always_open: true,
        ..Default::default()
    })
    .unwrap_err();
    assert!(errs.iter().any(|e| e.starts_with("NavMap bypass: spec expects Atrium -> Belfry CLOSED")), "{errs:?}");
    assert!(errs.iter().all(|e| e.contains("reached via:")), "every diagnostic carries a replayable trace");

    let errs = tower::verify_navmap_all_reachable(&TowerNavMesh {
        dumbwaiter_one_way: true,
        ..Default::default()
    })
    .unwrap_err();
    assert!(errs.iter().any(|e| e.starts_with("NavMap mismatch: spec expects Library -> Workshop OPEN")), "{errs:?}");
}

#[test]
fn exhaustive_verification_finds_bugs_a_single_state_check_misses() {
    let buggy = TowerNavMesh {
        library_door_opens_after_first_hit: true,
        ..Default::default()
    };
    // The bug is invisible in the initial state...
    let rt = tower::GameRuntime::new();
    assert!(rt.verify_navmap_contract(&buggy).is_ok());
    // ...but the exhaustive verifier reaches the state where the Sentry has been hit once.
    let errs = rt.verify_navmap_all_reachable(&buggy).unwrap_err();
    let bypass = errs
        .iter()
        .find(|e| e.starts_with("NavMap bypass: spec expects Gallery -> Library CLOSED"))
        .unwrap_or_else(|| panic!("{errs:?}"));
    assert!(bypass.contains("sentry_hp=1"), "{bypass}");
    assert!(bypass.contains("FightSentry::Win"), "{bypass}");
}

#[test]
fn exhaustive_verification_fails_closed_when_truncated() {
    let errs = tower::verify_navmap_all_reachable_bounded(&TowerNavMesh::default(), 50).unwrap_err();
    assert!(errs[0].contains("fail-closed"), "{errs:?}");
}

struct DungeonNavMesh;

impl dungeon::NavMapEngine for DungeonNavMesh {
    fn navmesh_edge_walkable(&self, s: &dungeon::StateSnapshot, from: dungeon::Region, to: dungeon::Region) -> bool {
        use dungeon::Region::*;
        let vault_open = s.lever_pulled && !s.guard_alive && s.inv.contains(dungeon::Item::Key.id() as u32);
        match (from, to) {
            (Entry, Courtyard) | (Courtyard, Entry) | (Entry, Shrine) | (Shrine, Entry) => true,
            (Shrine, Courtyard) | (Vault, Entry) => true,
            (Courtyard, Vault) | (Vault, Courtyard) => vault_open,
            _ => false,
        }
    }
}

#[test]
fn dungeon_navmesh_verified_in_every_reachable_state() {
    let cov = dungeon::verify_navmap_all_reachable(&DungeonNavMesh).expect("faithful dungeon navmesh");
    assert_eq!(cov.gated_pairs.len(), 2, "only the Vault door is state-gated");
}
