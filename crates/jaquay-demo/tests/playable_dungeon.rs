use jaquay_demo::dungeon::{GameEvent, Region};
use jaquay_demo::session::{DungeonGame, GameMode};
use jaquay_demo::tilemap::{DungeonTilemap, Pos};
use std::process::Command;

#[test]
fn exhaustive_tilemap_navmap_contract_passes() {
    let game = DungeonGame::new();
    let cov = game
        .runtime
        .verify_navmap_all_reachable(&game.tilemap)
        .expect("faithful 2D tilemap must match verified NavMap across all reachable states");
    assert!(cov.states_explored > 10, "expected non-trivial reachable state space");
    assert!(cov.edge_queries > 100, "expected exhaustive edge checks");
}

#[test]
fn mutated_tilemaps_are_caught_by_navmap_contract() {
    let game = DungeonGame::new();

    // Mutant 1: walling off the one-way Shrine -> Courtyard drop ledge.
    let walled = DungeonTilemap::faithful().with_walled_ledge();
    let errs = game
        .runtime
        .verify_navmap_all_reachable(&walled)
        .expect_err("walled ledge mutant must be rejected");
    assert!(
        errs.iter().any(|e| e.contains("Shrine") && e.contains("Courtyard")),
        "expected Shrine -> Courtyard mismatch, got: {errs:?}"
    );

    // Mutant 2: Vault door trigger forgets to require Key in inv.
    let ignores_key = DungeonTilemap::faithful().with_vault_door_ignores_key();
    let errs = game
        .runtime
        .verify_navmap_all_reachable(&ignores_key)
        .expect_err("vault_door_ignores_key mutant must be rejected");
    assert!(
        errs.iter().any(|e| e.contains("Vault")),
        "expected Vault bypass mismatch, got: {errs:?}"
    );

    // Mutant 3: Vault door collider stays stuck closed.
    let stuck_closed = DungeonTilemap::faithful().with_vault_door_stuck_closed();
    let errs = game
        .runtime
        .verify_navmap_all_reachable(&stuck_closed)
        .expect_err("vault_door_stuck_closed mutant must be rejected");
    assert!(
        errs.iter().any(|e| e.contains("Vault")),
        "expected Vault blocked mismatch, got: {errs:?}"
    );
}

#[test]
fn full_playable_winning_playthrough_with_retreat_puzzle_retry_detour_and_chute() {
    let mut game = DungeonGame::new();
    assert_eq!(game.snapshot().loc, Region::Entry);
    assert_eq!(game.player_pos, Pos { x: 4, y: 2 });

    // Walk tile-by-tile East from Entry (4,2) across doorway (8,2) into Shrine (9,2).
    let outs = game.run_script(&["e", "e", "e", "e"]);
    assert_eq!(game.snapshot().loc, Region::Shrine);
    assert_eq!(game.player_pos, Pos { x: 9, y: 2 });
    assert!(outs.last().unwrap().messages[0].contains("Entered Shrine"));

    // Fail the Rune Puzzle first — must emit RunePuzzleFailed and allow retry without softlock.
    let fail_out = game.run_script(&["puzzle", "XYZ"]);
    assert!(matches!(game.mode, GameMode::Explore));
    assert!(!game.has_key());
    assert_eq!(fail_out[1].events, vec![GameEvent::RunePuzzleFailed]);

    // Retry and solve the Rune Puzzle -> acquires Key and +5 gold (5 -> 10).
    let solve_out = game.run_script(&["puzzle", "LSK"]);
    assert!(game.has_key());
    assert_eq!(game.snapshot().gold, 10);
    assert_eq!(solve_out[1].events, vec![GameEvent::RunePuzzleSolved]);

    // Talk to ShrineSage -> choose [0] (<<once>> + <<detour AncientHistory>> -> +5 gold -> 15).
    let talk_out = game.run_script(&["talk", "0"]);
    assert!(matches!(game.mode, GameMode::Explore));
    assert_eq!(game.snapshot().gold, 15);
    assert!(
        talk_out[1]
            .lines
            .iter()
            .any(|l| l.line_id.as_deref() == Some("lore_01")),
        "expected AncientHistory detour line lore_01, got: {:?}",
        talk_out[1].lines
    );
    assert!(
        talk_out[1]
            .lines
            .iter()
            .any(|l| l.line_id.as_deref() == Some("sage_02")),
        "expected return line sage_02"
    );
    assert_eq!(talk_out[1].events, vec![GameEvent::SageBlessing]);

    // Re-talk to ShrineSage: <<once>> choice 0 must now be pruned (only Farewell choice 1 left).
    game.handle_command("talk");
    let choices = game.runtime.available_choices();
    assert_eq!(choices.len(), 1);
    assert_eq!(choices[0].1, "Farewell");
    game.handle_command(&choices[0].0.to_string());
    assert!(matches!(game.mode, GameMode::Explore));

    // Walk tile-by-tile onto the one-way drop ledge (13,2) -> South across `v` (13,3) -> Courtyard (13,4).
    game.run_script(&["e", "e", "e", "e", "s"]);
    assert_eq!(game.snapshot().loc, Region::Courtyard);
    assert_eq!(game.player_pos, Pos { x: 13, y: 4 });

    // Trying to climb back North up the one-way ledge must be blocked!
    let blocked_climb = game.handle_command("n");
    assert_eq!(game.snapshot().loc, Region::Courtyard);
    assert_eq!(game.player_pos, Pos { x: 13, y: 4 });
    assert!(blocked_climb.messages[0].contains("One-way ledge"));

    // Vault is still sealed (lever not pulled, guard still alive).
    let blocked_vault = game.handle_command("go Vault");
    assert_eq!(game.snapshot().loc, Region::Courtyard);
    assert!(blocked_vault.messages[0].contains("blocks"));

    // Engage Sentinel in turn-based combat and Retreat -> avatar must sync back to Entry!
    game.run_script(&["fight", "strike", "retreat"]);
    assert!(matches!(game.mode, GameMode::Explore));
    assert_eq!(game.snapshot().loc, Region::Entry);
    assert_eq!(game.tilemap.region_at(game.player_pos), Some(Region::Entry));
    assert!(game.snapshot().guard_alive);

    // Return to Courtyard, pull lever, and defeat Sentinel via two heavy strikes (5 + 5 >= 9 HP).
    let fight_outs = game.run_script(&["go Courtyard", "pull", "fight", "heavy", "heavy"]);
    assert!(game.snapshot().lever_pulled);
    assert!(!game.snapshot().guard_alive);
    assert!(fight_outs[1].events.contains(&GameEvent::LeverPulled));
    assert!(fight_outs[4].events.contains(&GameEvent::GuardDefeated));
    assert!(game.tilemap.vault_door_open(&game.snapshot()));

    // Enter Vault, talk to VaultKeeper, claim the Relic (-5 gold: 15 -> 10).
    let vault_outs = game.run_script(&["go Vault", "talk", "0"]);
    assert_eq!(game.snapshot().loc, Region::Vault);
    assert!(game.snapshot().has_relic);
    assert_eq!(game.snapshot().gold, 10);
    assert_eq!(vault_outs[2].events, vec![GameEvent::GrantRelic]);

    // Walk tile-by-tile from Vault spawn (4,8) West to (3,8) and North up escape chute `^` (3,7) -> Entry (3,6).
    game.run_script(&["w", "n"]);
    assert_eq!(game.snapshot().loc, Region::Entry);
    assert_eq!(game.player_pos, Pos { x: 3, y: 6 });
    assert!(game.snapshot().has_relic);

    // Live in-game NavMap check must pass.
    let ver = game.handle_command("verify");
    assert!(ver.messages[0].contains("NavMap contract OK"));
}

#[test]
fn save_and_load_roundtrip_and_fail_closed_tamper_rejection() {
    let mut game = DungeonGame::new();
    game.run_script(&["go Shrine", "puzzle", "LSK", "go Courtyard", "pull"]);
    let snap_before = game.snapshot();
    assert_eq!(snap_before.loc, Region::Courtyard);
    assert!(snap_before.lever_pulled);
    assert!(game.has_key());

    let valid_save = game.save_json();

    // Load into a fresh game and verify exact state + avatar region synchronization.
    let mut restored = DungeonGame::new();
    restored
        .load_json_reachable(&valid_save)
        .expect("valid reachable save must load cleanly");
    assert_eq!(restored.snapshot(), snap_before);
    assert_eq!(
        restored.tilemap.region_at(restored.player_pos),
        Some(Region::Courtyard)
    );

    // Tamper test 1: mutate gold without updating checksum -> MUST fail closed and preserve state.
    let tampered = valid_save.replace("\"gold\": 10", "\"gold\": 99");
    assert_ne!(tampered, valid_save);
    let err = restored
        .load_json_reachable(&tampered)
        .expect_err("tampered checksum save must be rejected");
    let err_msg = err.to_string().to_ascii_lowercase();
    assert!(
        err_msg.contains("checksum")
            || err_msg.contains("tamper")
            || err_msg.contains("mismatch"),
        "expected checksum/mismatch rejection, got: {err}"
    );
    assert_eq!(restored.snapshot(), snap_before);

    // Tamper test 2: corrupted JSON syntax -> MUST fail closed and preserve state.
    assert!(restored.load_json_reachable("{not valid json").is_err());
    assert_eq!(restored.snapshot(), snap_before);
}

#[test]
fn cli_binary_verify_navmap_and_scripted_mode() {
    let bin = env!("CARGO_BIN_EXE_jaquay-demo");

    let ver = Command::new(bin)
        .args(["--scenario", "mini", "--verify-navmap"])
        .output()
        .expect("run jaquay-demo --scenario mini --verify-navmap");
    assert!(
        ver.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&ver.stderr)
    );
    let ver_stdout = String::from_utf8_lossy(&ver.stdout);
    assert!(ver_stdout.contains("[PASS] Exhaustive NavMap contract verified"));

    let script = "go Shrine; puzzle; LSK; go Courtyard; pull; fight; heavy; heavy; go Vault; talk; 0; go Entry; quit";
    let run = Command::new(bin)
        .args(["--scenario", "mini", "--script", script])
        .output()
        .expect("run jaquay-demo --scenario mini --script");
    assert!(
        run.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(stdout.contains("JAQUAYSCRIPT PLAYABLE DEMO"));
    assert!(stdout.contains("[EVENT] GrantRelic"));
    assert!(stdout.contains("Relic=CLAIMED!"));
}
