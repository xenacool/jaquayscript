use jaquay_checker::{
    FailureClass, InvestigateConfig, InvestigateOverrides, audit_investigate,
};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;

fn compile(src: &str) -> jaquay_ir::CompiledProgram {
    let ast = parse_program(src).expect("valid JaquayScript fixture");
    compile_program(&ast).expect("compiles cleanly")
}

/// Broken detective investigation exhibiting all audited anti-patterns:
/// 1. `PickLock` white check has a `PureStall` `<<fail>>` arm (no state change / branch / emit).
/// 2. `ConfrontSuspect` red check has a `TerminalUncaught` fail arm (softlocks `no_softlock`).
/// 3. `clue_ledger` is an orphan clue (written by `InspectDesk`, never read anywhere).
/// 4. `region:Vault` has only 1 reachable unlock pathway (`has_locker_key`), while `impossible_pass`
///    is a dead unreachable `||` disjunct that must NOT inflate the count.
/// 5. `ReturnLockerKey` prematurely clears `has_locker_key`, permanently locking `Archive -> Vault`.
const BROKEN_INVESTIGATION_SRC: &str = r#"
region Office, Archive, Vault;

state {
    loc: region = Office;
    perception: int[1..3] = 1;
    has_locker_key: bool = true;
    impossible_pass: bool = false;
    clue_ledger: bool = false;
    lock_opened: bool = false;
    case_botched: bool = false;
    case_solved: bool = false;
}

navmap {
    edge Office <-> Archive when true;
    edge Archive <-> Vault when has_locker_key || impossible_pass;
}

action InspectDesk() {
    requires at(Office) && !clue_ledger;
    modifies clue_ledger;
    clue_ledger = true;
}

action ReturnLockerKey() {
    requires at(Office) && has_locker_key;
    modifies has_locker_key;
    has_locker_key = false;
}

action StudyNotes() {
    requires at(Archive) && perception < 2;
    modifies perception;
    perception += 1;
}

title: InvestigationDesk
location: Archive
requires: !case_solved && !case_botched
modifies: lock_opened, case_solved, case_botched
---
Detective: Time to test a theory. #line:inv_intro
-> Pick the cabinet lock <<white_check PickLock on perception prob 1/2>>
    <<pass>>
        <<set lock_opened = true>>
        Narrator: The latch springs open. #line:pick_pass
    <<fail>>
        Narrator: Nothing happens. Try again later. #line:pick_stall
    <<endcheck>>
-> Confront the suspect directly <<red_check ConfrontSuspect prob 1/2>>
    <<pass>>
        <<set case_solved = true>>
        Narrator: The suspect breaks down and confesses! #line:conf_pass
    <<fail>>
        <<set case_botched = true>>
        Narrator: The suspect slips away into the fog forever. #line:conf_fail
    <<endcheck>>
-> Leave
    Narrator: Stepping back for now. #line:inv_leave
===

action SolveFromVault() {
    requires at(Vault) && !case_solved && !case_botched;
    modifies case_solved;
    case_solved = true;
}

no_softlock MainCase: AG(EF(case_solved));
"#;

/// Fixed detective investigation passing both `--min-paths 2` and strict Rule-of-Three (`--min-paths 3`):
/// - `PickLock` fail arm mutates `jammed_latch = true` and emits `LatchJammed` (`Substantive`).
/// - `ConfrontSuspect` fail arm sets `suspect_fled = true`, keeping `SolveFromVault` reachable (`Substantive`).
/// - `clue_ledger` is wired as an unlock pathway into `Vault` (zero orphan clues).
/// - `Vault` has 3 reachable independent unlock pathways (`has_locker_key`, `clue_ledger`, `found_vent`).
/// - `ReturnLockerKey` is only enabled after `vault_searched` (zero premature consumption).
const FIXED_INVESTIGATION_SRC: &str = r#"
region Office, Archive, Maintenance, Vault;

state {
    loc: region = Office;
    perception: int[1..3] = 1;
    has_locker_key: bool = true;
    clue_ledger: bool = false;
    found_vent: bool = false;
    jammed_latch: bool = false;
    lock_opened: bool = false;
    suspect_fled: bool = false;
    vault_searched: bool = false;
    case_solved: bool = false;
}

navmap {
    edge Office <-> Archive when true;
    edge Office <-> Maintenance when true;
    edge Archive <-> Vault when has_locker_key || clue_ledger;
    edge Maintenance <-> Vault when found_vent;
}

action InspectDesk() {
    requires at(Office) && !clue_ledger;
    modifies clue_ledger;
    clue_ledger = true;
}

action PryVent() {
    requires at(Maintenance) && !found_vent;
    modifies found_vent;
    found_vent = true;
}

action ReturnLockerKey() {
    requires at(Office) && has_locker_key && vault_searched;
    modifies has_locker_key;
    has_locker_key = false;
}

action StudyNotes() {
    requires at(Archive) && perception < 2;
    modifies perception;
    perception += 1;
}

title: InvestigationDesk
location: Archive
requires: !case_solved
modifies: lock_opened, jammed_latch, suspect_fled, case_solved
---
Detective: Time to test a theory. #line:inv_intro
-> Pick the cabinet lock <<white_check PickLock on perception prob 1/2>>
    <<pass>>
        <<set lock_opened = true>>
        Narrator: The latch springs open. #line:pick_pass
    <<fail>>
        <<set jammed_latch = true>>
        <<emit LatchJammed>>
        Narrator: Your pick snaps, jamming the bolt—forcing you toward the archive or vents. #line:pick_forward
    <<endcheck>>
-> Confront the suspect directly <<red_check ConfrontSuspect prob 1/2>>
    <<pass>>
        <<set case_solved = true>>
        Narrator: The suspect breaks down and confesses! #line:conf_pass
    <<fail>>
        <<set suspect_fled = true>>
        <<emit SuspectAlerted>>
        Narrator: They bolt for the docks—you'll need vault proof to catch them. #line:conf_forward
    <<endcheck>>
-> Leave
    Narrator: Stepping back for now. #line:inv_leave
===

action SearchVault() {
    requires at(Vault) && !vault_searched;
    modifies vault_searched;
    vault_searched = true;
}

action SolveWithVaultProof() {
    requires at(Vault) && vault_searched && !case_solved;
    modifies case_solved;
    case_solved = true;
}

action SolveWithCabinetProof() {
    requires at(Archive) && (lock_opened || jammed_latch || suspect_fled) && vault_searched && !case_solved;
    modifies case_solved;
    case_solved = true;
}

no_softlock MainCase: AG(EF(case_solved));
"#;

#[test]
fn broken_investigation_flags_pure_stall_terminal_orphan_bottleneck_and_premature_loss() {
    let prog = compile(BROKEN_INVESTIGATION_SRC);
    let rep = audit_investigate(
        &prog,
        InvestigateConfig {
            max_states: 100_000,
            min_paths: 2,
        },
        &InvestigateOverrides::default(),
    )
    .expect("investigate audit succeeds");

    assert!(!rep.truncated);
    assert!(!rep.overall_pass, "broken investigation must fail audit");

    // 1. PureStall on `PickLock`
    let pick = rep
        .failure_checks
        .iter()
        .find(|f| f.name == "PickLock")
        .expect("PickLock audited");
    assert_eq!(pick.classification, FailureClass::PureStall);
    assert!(pick.trace_replayed);
    assert!(!pick.witness_trace.is_empty());

    // 2. TerminalUncaught on `ConfrontSuspect`
    let confront = rep
        .failure_checks
        .iter()
        .find(|f| f.name == "ConfrontSuspect")
        .expect("ConfrontSuspect audited");
    assert_eq!(confront.classification, FailureClass::TerminalUncaught);
    assert!(confront.trace_replayed);
    assert!(!confront.witness_trace.is_empty());

    // 3. Orphan clue `clue_ledger`
    assert!(
        rep.orphan_clues.iter().any(|c| c.clue == "clue_ledger"),
        "expected orphan clue `clue_ledger`, got: {:?}",
        rep.orphan_clues
    );

    // 4. Single-path bottleneck on `region:Vault` with dead disjunct excluded
    let vault = rep
        .gate_redundancy
        .iter()
        .find(|g| g.gate == "region:Vault")
        .expect("region:Vault audited");
    assert_eq!(vault.independent_paths, 1);
    assert!(vault.below_threshold);
    assert_eq!(
        vault.dead_disjuncts.len(),
        1,
        "unreachable `impossible_pass` must be reported as dead disjunct, got: {:?}",
        vault.dead_disjuncts
    );

    // 5. Premature consumption trap on `ReturnLockerKey`
    let trap = rep
        .premature_consumptions
        .iter()
        .find(|p| p.item == "has_locker_key" && p.transition.contains("ReturnLockerKey"))
        .expect("expected premature consumption trap for has_locker_key via ReturnLockerKey");
    assert!(trap.trace_replayed);
    assert!(
        trap.lost_consumers
            .iter()
            .any(|c| c == "nav:Archive->Vault"),
        "expected nav:Archive->Vault in lost_consumers, got: {:?}",
        trap.lost_consumers
    );
}

#[test]
fn fixed_investigation_passes_rule_of_three_and_failure_forward() {
    let prog = compile(FIXED_INVESTIGATION_SRC);
    let rep = audit_investigate(
        &prog,
        InvestigateConfig {
            max_states: 100_000,
            min_paths: 3,
        },
        &InvestigateOverrides::default(),
    )
    .expect("investigate audit succeeds");

    assert!(!rep.truncated);
    assert!(
        rep.failure_checks
            .iter()
            .all(|f| f.classification == FailureClass::Substantive),
        "all checks in fixed fixture should be Substantive, got: {:?}",
        rep.failure_checks
    );
    assert!(
        rep.orphan_clues.is_empty(),
        "expected 0 orphan clues, got: {:?}",
        rep.orphan_clues
    );
    assert!(
        rep.premature_consumptions.is_empty(),
        "expected 0 premature consumption traps, got: {:?}",
        rep.premature_consumptions
    );
    let vault = rep
        .gate_redundancy
        .iter()
        .find(|g| g.gate == "region:Vault")
        .expect("region:Vault audited");
    assert_eq!(vault.independent_paths, 3);
    assert!(!vault.below_threshold);
    assert!(
        rep.overall_pass,
        "fixed investigation must pass strict Rule-of-Three (--min-paths 3): {:?}",
        rep.gate_redundancy
    );
}

#[test]
fn non_terminal_respawn_safe_vs_inescapable_trap_and_truncation() {
    let safe_respawn = r#"
enum DuelOutcome { Victory, Defeat }

region SanctuarySlab, Arena, SecretAlcove;

state {
    loc: region = Arena;
    revival_count: int[0..3] = 0;
    memory_unlocked: bool = false;
    won: bool = false;
}

navmap {
    edge SanctuarySlab <-> Arena when true;
    edge SanctuarySlab <-> SecretAlcove when revival_count >= 1 || memory_unlocked;
}

host action DuelWraith() -> DuelOutcome {
    requires at(Arena) && !won;
    modifies loc, revival_count, won;
    match outcome {
        Victory => {
            won = true;
        }
        Defeat => {
            loc = SanctuarySlab;
            revival_count +|= 1;
            emit ReturnedToSlab(revival_count);
        }
    }
}

action ClaimSlabMemory() {
    requires at(SanctuarySlab) && revival_count >= 1 && !memory_unlocked;
    modifies memory_unlocked;
    memory_unlocked = true;
}

no_softlock CanWin: AG(EF(won));
"#;

    let prog_safe = compile(safe_respawn);
    let rep_safe = audit_investigate(
        &prog_safe,
        InvestigateConfig {
            max_states: 100_000,
            min_paths: 2,
        },
        &InvestigateOverrides::default(),
    )
    .expect("safe respawn audit succeeds");

    let resp = rep_safe
        .respawn_audit
        .as_ref()
        .expect("expected respawn_audit to detect Defeat / revival_count");
    assert_eq!(resp.counter_var.as_deref(), Some("revival_count"));
    assert_eq!(resp.min_counter, Some(0));
    assert_eq!(resp.max_counter, Some(3));
    assert!(!resp.inescapable_loop);
    assert!(!resp.locks_out_main_goal);
    assert!(!resp.downstream_readers.is_empty());
    assert!(rep_safe.overall_pass, "safe respawn must pass: {rep_safe:?}");

    // Mutated version: Defeat teleports player to `SealedPit` with no exit except repeating Defeat.
    let trap_respawn = r#"
enum DuelOutcome { Victory, Defeat }

region Arena, SealedPit;

state {
    loc: region = Arena;
    revival_count: int[0..3] = 0;
    won: bool = false;
}

navmap {
    edge Arena -> SealedPit when false;
}

host action DuelWraith() -> DuelOutcome {
    requires (at(Arena) || at(SealedPit)) && !won;
    modifies loc, revival_count, won;
    match outcome {
        Victory => {
            if at(Arena) {
                won = true;
            }
        }
        Defeat => {
            loc = SealedPit;
            revival_count +|= 1;
            emit TrappedInPit;
        }
    }
}

no_softlock CanWin: AG(EF(won));
"#;

    let prog_trap = compile(trap_respawn);
    let rep_trap = audit_investigate(
        &prog_trap,
        InvestigateConfig {
            max_states: 100_000,
            min_paths: 1,
        },
        &InvestigateOverrides::default(),
    )
    .expect("trap respawn audit succeeds");
    assert!(!rep_trap.overall_pass);
    let resp_trap = rep_trap.respawn_audit.as_ref().expect("respawn audit present");
    assert!(resp_trap.locks_out_main_goal);
    assert!(resp_trap.trace_replayed);

    // Fail-closed truncation check (I-Inv6).
    let trunc = audit_investigate(
        &prog_safe,
        InvestigateConfig {
            max_states: 2,
            min_paths: 2,
        },
        &InvestigateOverrides::default(),
    )
    .expect("returns truncated report");
    assert!(trunc.truncated);
    assert!(!trunc.overall_pass);
}
