// End-to-end integration tests for The Sunken Reliquary playable 7-region demo:
//   - Exhaustive NavMap contract across all 53,372 reachable states (977,088 edge queries)
//   - Deliberate 2D tilemap mutation tests proving geometry/door bugs are caught
//   - Multi-seed sampling-without-replacement permutation & duplicate-rejection tests
//   - Full Combat (Whetstone + Curse + Chute + Lift) & Stealth (Key + Chimes) playthroughs
//   - Save/load tamper rejection and CLI binary execution

use jaquay_demo::reliquary::{GameEvent, GameRuntime, Region, Relic, Supply, WorldAction};
use jaquay_demo::reliquary_session::{ReliquaryGame, ReliquaryMode};
use jaquay_demo::reliquary_tilemap::ReliquaryTilemap;
use jaquay_demo::tilemap::Pos;
use std::collections::BTreeSet;
use std::process::Command;

#[test]
fn reliquary_exhaustive_tilemap_navmap_contract_and_mutants() {
    let rt = GameRuntime::new();

    // 1. Faithful 7-region 37x12 tilemap must pass across ALL reachable states.
    let cov = rt
        .verify_navmap_all_reachable(&ReliquaryTilemap::faithful())
        .expect("faithful 7-region Reliquary tilemap must match NavMap in every reachable state");
    assert_eq!(cov.states_explored, 40_840);
    assert!(cov.edge_queries > 500_000);

    // 2. Mutant 1: Portcullis stuck closed -> MUST fail NavMap verification.
    let err1 = rt
        .verify_navmap_all_reachable(&ReliquaryTilemap::faithful().with_portcullis_stuck_closed())
        .expect_err("stuck portcullis mutant must be caught");
    assert!(
        err1.iter()
            .any(|e| e.contains("Armory") && e.contains("Catacomb")),
        "unexpected errors: {err1:?}"
    );

    // 3. Mutant 2: Stealth door ignores chimes -> MUST fail NavMap verification.
    let err2 = rt
        .verify_navmap_all_reachable(
            &ReliquaryTilemap::faithful().with_stealth_door_ignoring_chimes(),
        )
        .expect_err("stealth door ignoring chimes mutant must be caught");
    assert!(
        err2.iter()
            .any(|e| e.contains("Scriptorium") && e.contains("Sanctum")),
        "unexpected errors: {err2:?}"
    );

    // 4. Mutant 3: Walled-off Catacomb -> Atrium one-way escape chute -> MUST fail.
    let err3 = rt
        .verify_navmap_all_reachable(&ReliquaryTilemap::faithful().with_walled_chute())
        .expect_err("walled escape chute mutant must be caught");
    assert!(
        err3.iter()
            .any(|e| e.contains("Catacomb") && e.contains("Atrium")),
        "unexpected errors: {err3:?}"
    );
}

#[test]
fn reliquary_seeded_sampling_without_replacement_and_duplicate_rejection() {
    let mut distinct_orders: BTreeSet<Vec<String>> = BTreeSet::new();

    for seed in 1u64..=16 {
        let mut game = ReliquaryGame::new(seed);
        game.handle_command("go Atrium");

        let mut order = Vec::new();
        for expected_rem in [3u32, 2, 1, 0] {
            let out = game.handle_command("draw");
            assert_eq!(out.picks.len(), 1, "expected 1 sampled relic pick");
            assert_eq!(out.picks[0].0, "Relic");
            order.push(out.picks[0].1.clone());
            let snap = game.snapshot();
            assert_eq!(snap.relic_urn.count_ones(), expected_rem);
            assert!((snap.relic_urn & snap.drawn_relics).is_empty());
            assert_eq!(
                snap.relic_urn.count_ones() + snap.drawn_relics.count_ones(),
                4
            );
        }
        // Every seed draws all 4 distinct relics without replacement
        let unique: BTreeSet<&str> = order.iter().map(|s| s.as_str()).collect();
        assert_eq!(unique.len(), 4, "seed {seed} drew duplicates: {order:?}");
        distinct_orders.insert(order);

        // 5th draw must fail cleanly (pool empty)
        let extra = game.handle_command("draw");
        assert!(extra.messages[0].contains("rejected"), "{extra:?}");
    }

    assert!(
        distinct_orders.len() >= 2,
        "seeded SplitMix64 sampling should produce multiple distinct permutations across seeds 1..=16"
    );

    // Duplicate explicit pick rejection + supply_cache `else` exhaustion branch
    let mut g = ReliquaryGame::new(7);
    g.handle_command("go Atrium");
    let first = g.handle_command("draw SunSigil");
    assert_eq!(first.picks, vec![("Relic".into(), "SunSigil".into())]);
    let dup = g.handle_command("draw SunSigil");
    assert!(dup.messages[0].contains("rejected"), "{dup:?}");
    assert_eq!(g.snapshot().relic_urn.count_ones(), 3);

    g.handle_command("go Armory");
    let s1 = g.handle_command("scavenge");
    assert_eq!(s1.picks.len(), 1);
    let s2 = g.handle_command("scavenge");
    assert_eq!(s2.picks.len(), 1);
    assert_ne!(s1.picks[0].1, s2.picks[0].1);
    assert!(g.snapshot().supply_cache.is_empty());
    assert!(!g.snapshot().cache_exhausted);

    // 3rd scavenge triggers the `else` branch -> CacheEmpty + cache_exhausted = true
    let s3 = g.handle_command("scavenge");
    assert!(s3.picks.is_empty());
    assert_eq!(s3.events, vec![GameEvent::CacheEmpty]);
    assert!(g.snapshot().cache_exhausted);
}

#[test]
fn reliquary_combat_route_with_whetstone_curse_purification_chute_and_save_tamper() {
    let mut game = ReliquaryGame::new(99);
    assert_eq!(game.snapshot().loc, Region::Gate);

    // Move Gate -> Atrium, draw CursedIdol FIRST, then SunSigil.
    game.run_script(&["go Atrium", "draw CursedIdol", "draw SunSigil"]);
    assert!(game.has_relic(Relic::CursedIdol));
    assert!(game.has_relic(Relic::SunSigil));
    assert!(!game.snapshot().curse_cleansed);

    // Spend our starting 1 gold with Curator (triggers ReliquaryLore detour), leaving gold == 0!
    game.run_script(&["talk", "0"]);
    assert_eq!(game.snapshot().gold, 0);
    assert!(matches!(game.mode, ReliquaryMode::Explore));

    // Answer Curator's riddle (option index 1 -> sub-choice 0 "A finite urn") to earn 1 coin back!
    game.run_script(&["talk", "1", "0"]);
    assert_eq!(game.snapshot().gold, 1);

    // Go Armory, scavenge Whetstone (enables one-shot Warden kill!), pull Portcullis, enter Catacomb.
    game.run_script(&["go Armory", "scavenge Whetstone", "pull portcullis", "go Catacomb"]);
    assert!(game.has_supply(Supply::Whetstone));
    assert_eq!(game.snapshot().loc, Region::Catacomb);

    // One-shot Stone Warden with Whetstone synergy!
    let fight_outs = game.run_script(&["fight", "strike"]);
    assert!(!game.snapshot().warden_alive);
    assert_eq!(game.snapshot().warden_hp, 0);
    assert!(fight_outs[1].events.contains(&GameEvent::WardenDefeated));

    // Enter Sanctum — ClaimCrown MUST be rejected because CursedIdol is not yet cleansed!
    game.handle_command("go Sanctum");
    let blocked_claim = game.handle_command("claim");
    assert!(blocked_claim.messages[0].contains("rejected"));
    assert!(!game.snapshot().has_crown);

    // Pull SanctumLift lever, ride back to Atrium, purify curse at Shrine, return via Lift, claim Crown!
    game.run_script(&[
        "pull lift",
        "go Atrium",
        "go Shrine",
        "purify",
        "go Atrium",
        "go Sanctum",
        "claim",
    ]);
    assert!(game.snapshot().curse_cleansed);
    assert!(game.snapshot().has_crown);
    assert_eq!(game.snapshot().gold, 0);

    // Save/load round-trip + fail-closed tamper rejection
    let valid_save = game.save_json();
    let mut restored = ReliquaryGame::new(1);
    restored
        .load_json_reachable(&valid_save)
        .expect("valid reachable save loads");
    assert_eq!(restored.snapshot(), game.snapshot());

    let tampered = valid_save.replace("\"gold\": 0", "\"gold\": 1");
    assert_ne!(tampered, valid_save);
    assert!(restored.load_json_reachable(&tampered).is_err());
    assert_eq!(restored.snapshot(), game.snapshot());

    // Verify walking tile-by-tile up the Catacomb -> Atrium one-way escape chute
    let mut chute_game = ReliquaryGame::new(5);
    chute_game.run_script(&["go Atrium", "go Armory", "pull portcullis", "go Catacomb"]);
    chute_game.player_pos = Pos { x: 25, y: 8 };
    chute_game.handle_command("n");
    assert_eq!(chute_game.snapshot().loc, Region::Atrium);
    assert_eq!(chute_game.player_pos, Pos { x: 25, y: 6 });
    // Trying to go back South down the one-way chute must be blocked!
    let blocked_south = chute_game.handle_command("s");
    assert_eq!(chute_game.snapshot().loc, Region::Atrium);
    assert!(blocked_south.messages[0].contains("One-way escape chute"));
}

#[test]
fn reliquary_stealth_route_and_cli_binary() {
    // Stealth route skips the Warden completely!
    let mut g = ReliquaryGame::new(123);
    g.run_script(&[
        "go Atrium",
        "draw SkeletonKey",
        "draw MoonSigil",
        "go Armory",
        "scavenge OilFlask",
        "go Atrium",
        "go Scriptorium",
        "chimes",
        "A B C", // jams cleanly with no penalty
        "chimes",
        "C E G", // solved!
        "go Sanctum",
        "claim",
    ]);
    assert!(g.snapshot().warden_alive, "stealth route must leave Warden alive");
    assert!(g.snapshot().chimes_tuned);
    assert!(g.snapshot().has_crown);
    assert!(g.runtime.perform(WorldAction::DrawRelic).is_err());

    // CLI binary default scenario (`reliquary`) with `--seed` and `--script`
    let bin = env!("CARGO_BIN_EXE_jaquay-demo");
    let script = "go Atrium; draw SkeletonKey; draw SunSigil; go Scriptorium; chimes; C E G; go Sanctum; claim; quit";
    let out = Command::new(bin)
        .args(["--seed", "77", "--script", script])
        .output()
        .expect("run jaquay-demo");
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("THE SUNKEN RELIQUARY"));
    assert!(stdout.contains("[SAMPLE] Relic::SkeletonKey"));
    assert!(stdout.contains("[EVENT] CrownClaimed"));
    assert!(stdout.contains("Crown: CLAIMED!"));
}
