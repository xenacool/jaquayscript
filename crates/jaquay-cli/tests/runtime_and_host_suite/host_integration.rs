// Compiles and executes the actual Dafny-style generated Rust host integration module!
mod generated_dungeon {
    include!("../../../../examples/mini_jaquays/generated_dungeon.rs");
}

use generated_dungeon::*;
use jaquay_codegen::generate_rust_module;
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;

struct MockGameNavMesh {
    /// Deliberate level-design bug: missing wall allows walking Courtyard -> Vault even when locked!
    missing_vault_wall_bug: bool,
    /// Deliberate navmesh rebuild bug: vault door link stayed blocked even after unlocking!
    stale_blocked_vault_door_bug: bool,
}

impl NavMapEngine for MockGameNavMesh {
    fn navmesh_edge_walkable(&self, state: &StateSnapshot, from: Region, to: Region) -> bool {
        let has_key = state.inv.contains(Item::Key.id() as u32);
        let vault_open = state.lever_pulled && !state.guard_alive && has_key;
        match (from, to) {
            (Region::Entry, Region::Courtyard) | (Region::Courtyard, Region::Entry) => true,
            (Region::Entry, Region::Shrine) | (Region::Shrine, Region::Entry) => true,
            (Region::Shrine, Region::Courtyard) => true, // one-way drop ledge
            (Region::Vault, Region::Entry) => true,      // one-way escape chute
            (Region::Courtyard, Region::Vault) | (Region::Vault, Region::Courtyard) => {
                if self.missing_vault_wall_bug {
                    true
                } else if self.stale_blocked_vault_door_bug {
                    false
                } else {
                    vault_open
                }
            }
            _ => false,
        }
    }
}

#[test]
fn generated_module_matches_source_with_zero_drift() {
    let src = include_str!("../../../../examples/mini_jaquays/dungeon.jaq");
    let ast = parse_program(src).expect("dungeon.jaq parses");
    let compiled = compile_program(&ast).expect("dungeon.jaq compiles");
    let fresh = generate_rust_module(&compiled);
    let committed = include_str!("../../../../examples/mini_jaquays/generated_dungeon.rs");
    assert_eq!(
        fresh, committed,
        "generated_dungeon.rs drifted from examples/mini_jaquays/dungeon.jaq"
    );
}

#[test]
fn generated_reliquary_matches_source_with_zero_drift() {
    let src = include_str!("../../../../examples/sunken_reliquary/reliquary.jaq");
    let ast = parse_program(src).expect("reliquary.jaq parses");
    let compiled = compile_program(&ast).expect("reliquary.jaq compiles");
    let fresh = generate_rust_module(&compiled);
    let committed = include_str!("../../../../examples/sunken_reliquary/generated_reliquary.rs");
    assert_eq!(
        fresh, committed,
        "generated_reliquary.rs drifted from examples/sunken_reliquary/reliquary.jaq"
    );
}

#[test]
fn end_to_end_dafny_host_playthrough_and_navmap_contract() {
    let mut rt = GameRuntime::new();
    let valid_nav = MockGameNavMesh {
        missing_vault_wall_bug: false,
        stale_blocked_vault_door_bug: false,
    };
    let missing_wall_nav = MockGameNavMesh {
        missing_vault_wall_bug: true,
        stale_blocked_vault_door_bug: false,
    };
    let stale_door_nav = MockGameNavMesh {
        missing_vault_wall_bug: false,
        stale_blocked_vault_door_bug: true,
    };

    // Initial state navmesh contract check: valid passes, missing-wall bypass fails!
    assert!(rt.verify_navmap_contract(&valid_nav).is_ok());
    let bypass_errs = rt
        .verify_navmap_contract(&missing_wall_nav)
        .expect_err("must detect unintended geometry bypass into locked Vault");
    assert!(
        bypass_errs.iter().any(|e| e.contains("NavMap bypass") && e.contains("Vault")),
        "unexpected bypass diagnostic: {bypass_errs:?}"
    );

    // 1. Move Entry -> Shrine, hear lore via <<detour AncientHistory>> + <<return>>, solve puzzle
    rt.move_to(Region::Shrine).expect("Entry -> Shrine open");
    let talk = rt.talk(DialogueNodeId::ShrineSage).expect("talk to sage");
    assert!(!talk.lines.is_empty());
    let choices = rt.available_choices();
    assert_eq!(choices.len(), 2);
    let lore_res = rt.choose(0).expect("choose ancient vault lore detour");
    assert!(lore_res.events.contains(&GameEvent::SageBlessing));
    assert!(
        lore_res
            .lines
            .iter()
            .any(|l| l.line_id.as_deref() == Some("lore_01")),
        "expected <<detour AncientHistory>> line lore_01 to execute"
    );
    assert_eq!(rt.snapshot().gold, 10);

    // Host puzzle fails once (safe retry), then succeeds
    let fail_res = rt
        .perform(WorldAction::SolveRunePuzzle(PuzzleOutcome::Failed))
        .expect("puzzle fail allowed");
    assert!(fail_res.events.contains(&GameEvent::RunePuzzleFailed));
    let solve_res = rt
        .perform(WorldAction::SolveRunePuzzle(PuzzleOutcome::Solved))
        .expect("puzzle solve succeeds");
    assert!(solve_res.events.contains(&GameEvent::RunePuzzleSolved));
    assert_eq!(rt.snapshot().gold, 15);

    // 2. Take one-way Jaquays drop ledge Shrine -> Courtyard (reverse is forbidden!)
    rt.move_to(Region::Courtyard)
        .expect("one-way Shrine -> Courtyard shortcut open");
    assert!(
        rt.move_to(Region::Shrine).is_err(),
        "cannot climb back up one-way ledge Courtyard -> Shrine"
    );

    // 3. Vault is still locked before lever & guard fight
    assert!(rt.move_to(Region::Vault).is_err());
    rt.perform(WorldAction::PullLever).expect("pull lever");
    let fight_res = rt
        .perform(WorldAction::FightGuard(CombatOutcome::Win))
        .expect("defeat guard");
    assert!(fight_res.events.contains(&GameEvent::GuardDefeated));

    // Now Vault is open: valid navmesh passes, stale blocked navmesh fails!
    assert!(rt.verify_navmap_contract(&valid_nav).is_ok());
    let blocked_errs = rt
        .verify_navmap_contract(&stale_door_nav)
        .expect_err("must detect blocked navmesh door after unlocking");
    assert!(
        blocked_errs
            .iter()
            .any(|e| e.contains("NavMap mismatch") && e.contains("Vault"))
    );

    // 4. Enter Vault, talk to VaultKeeper, claim relic, take escape chute back to Entry!
    rt.move_to(Region::Vault).expect("Vault now unlocked");
    rt.talk(DialogueNodeId::VaultKeeper)
        .expect("talk to VaultKeeper");
    let claim_res = rt.choose(0).expect("claim relic");
    assert!(claim_res.events.contains(&GameEvent::GrantRelic));
    assert!(rt.snapshot().has_relic);
    assert_eq!(rt.snapshot().gold, 10);

    rt.move_to(Region::Entry)
        .expect("one-way Vault -> Entry escape chute open");
    assert_eq!(rt.snapshot().loc, Region::Entry);
}
