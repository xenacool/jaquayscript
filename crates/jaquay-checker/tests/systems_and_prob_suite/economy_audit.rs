use jaquay_checker::{EconomyConfig, EconomyOverrides, SpendSoftlockKind, audit_economy};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;

fn compile(src: &str) -> jaquay_ir::CompiledProgram {
    let ast = parse_program(src).expect("valid JaquayScript fixture");
    compile_program(&ast).expect("compiles cleanly")
}

/// Broken fantasy CRPG economy exhibiting all 4 audited hazards simultaneously:
/// 1. Direct spend-softlock before a point-of-no-return (`BuyLuxury` drops `crowns` below the 6 needed post-gate).
/// 2. Irrecoverable key-item disposal (`SellSilverSeal` removes `SilverSeal` permanently, locking `Sanctum -> Vault`).
/// 3. 2-step buy/sell arbitrage cycle (`BuyTrinket` -4 -> `SellTrinket` +5, net +1 crown).
/// 4. Prepared-loadout coverage (`UnlockRune` has a fallback route; `MendingLight` is mandatory for `RescueAlly`).
const VULNERABLE_ECONOMY_SRC: &str = r#"
enum Item { SilverSeal, Trinket }
enum Spell { UnlockRune, MendingLight }

region Market, SideAlley, OuterGate, Sanctum, Vault;

state {
    loc: region = Market;
    crowns: int[0..12] = 6;
    inv: set<Item> = {SilverSeal};
    prepared: set<Spell> = {UnlockRune};
    passed_gate: bool = false;
    bought_luxury: bool = false;
    ally_saved: bool = false;
    relic_claimed: bool = false;
}

navmap {
    edge Market <-> SideAlley when true;
    edge Market -> OuterGate when true;
    edge Market -> Sanctum when (UnlockRune in prepared);
    edge SideAlley -> Sanctum when true;
    edge OuterGate -> Sanctum when passed_gate;
    edge Sanctum <-> Vault when (SilverSeal in inv);
}

action BuyLuxury() {
    requires at(Market) && !passed_gate && !bought_luxury && crowns >= 3;
    modifies crowns, bought_luxury;
    crowns -= 3;
    bought_luxury = true;
}

action BuyTrinket() {
    requires at(Market) && !passed_gate && (Trinket !in inv) && crowns >= 4;
    modifies crowns, inv;
    crowns -= 4;
    inv = inv union {Trinket};
}

action SellTrinket() {
    requires at(Market) && !passed_gate && (Trinket in inv) && crowns <= 7;
    modifies crowns, inv;
    crowns += 5;
    inv = inv diff {Trinket};
}

action SellSilverSeal() {
    requires at(Market) && !passed_gate && (SilverSeal in inv) && crowns <= 10;
    modifies crowns, inv;
    crowns += 2;
    inv = inv diff {SilverSeal};
}

action PrepareMending() {
    requires at(Market) && (MendingLight !in prepared);
    modifies prepared;
    prepared = {MendingLight};
}

action PrepareUnlock() {
    requires at(Market) && (UnlockRune !in prepared);
    modifies prepared;
    prepared = {UnlockRune};
}

action CrossGate() {
    requires at(OuterGate) && !passed_gate;
    modifies passed_gate;
    passed_gate = true;
}

action RescueAlly() {
    requires at(Sanctum) && !ally_saved && (MendingLight in prepared) && crowns >= 6;
    modifies crowns, ally_saved;
    crowns -= 6;
    ally_saved = true;
}

action ClaimRelic() {
    requires at(Vault) && !relic_claimed;
    modifies relic_claimed;
    relic_claimed = true;
}

reachable AllySaved: ally_saved;
reachable RelicClaimed: relic_claimed;
no_softlock MainGoal: AG(EF(relic_claimed));
"#;

/// Fixed fantasy CRPG economy:
/// - Non-arbitrageable shop pricing (BuyTrinket -5, SellTrinket +4 => net -1).
/// - SilverSeal can be bought back (`BuyBackSilverSeal`) so selling it is recoverable.
/// - Legitimate key consumption (`UnlockChest` consumes `IronKey` to set `chest_open = true`) produces ZERO false positives.
/// - Alternative rescue (`RescueWithSalve`) eliminates strict loadout lockouts.
const FIXED_ECONOMY_SRC: &str = r#"
enum Item { SilverSeal, IronKey, Trinket }
enum Spell { UnlockRune, MendingLight }

region Market, SideAlley, Sanctum, Vault;

state {
    loc: region = Market;
    crowns: int[0..12] = 6;
    inv: set<Item> = {SilverSeal, IronKey};
    prepared: set<Spell> = {UnlockRune};
    seal_at_shop: bool = false;
    chest_open: bool = false;
    ally_saved: bool = false;
    relic_claimed: bool = false;
}

navmap {
    edge Market <-> SideAlley when true;
    edge Market <-> Sanctum when (UnlockRune in prepared);
    edge SideAlley <-> Sanctum when true;
    edge Sanctum <-> Vault when (SilverSeal in inv);
}

action BuyTrinket() {
    requires at(Market) && (Trinket !in inv) && crowns >= 5;
    modifies crowns, inv;
    crowns -= 5;
    inv = inv union {Trinket};
}

action SellTrinket() {
    requires at(Market) && (Trinket in inv) && crowns <= 8;
    modifies crowns, inv;
    crowns += 4;
    inv = inv diff {Trinket};
}

action PawnSilverSeal() {
    requires at(Market) && (SilverSeal in inv) && !seal_at_shop && crowns <= 10;
    modifies crowns, inv, seal_at_shop;
    crowns += 2;
    inv = inv diff {SilverSeal};
    seal_at_shop = true;
}

action BuyBackSilverSeal() {
    requires at(Market) && (SilverSeal !in inv) && seal_at_shop && crowns >= 2;
    modifies crowns, inv, seal_at_shop;
    crowns -= 2;
    inv = inv union {SilverSeal};
    seal_at_shop = false;
}

action UnlockChest() {
    requires at(Market) && (IronKey in inv) && !chest_open;
    modifies inv, chest_open;
    inv = inv diff {IronKey};
    chest_open = true;
}

action PrepareMending() {
    requires at(Market) && (MendingLight !in prepared);
    modifies prepared;
    prepared = {MendingLight};
}

action PrepareUnlock() {
    requires at(Market) && (UnlockRune !in prepared);
    modifies prepared;
    prepared = {UnlockRune};
}

action RescueWithSpell() {
    requires at(Sanctum) && !ally_saved && (MendingLight in prepared);
    modifies ally_saved;
    ally_saved = true;
}

action RescueWithSalve() {
    requires at(Sanctum) && !ally_saved && chest_open;
    modifies ally_saved;
    ally_saved = true;
}

action ClaimRelic() {
    requires at(Vault) && !relic_claimed;
    modifies relic_claimed;
    relic_claimed = true;
}

reachable AllySaved: ally_saved;
reachable RelicClaimed: relic_claimed;
no_softlock MainGoal: AG(EF(relic_claimed && ally_saved));
"#;

#[test]
fn vulnerable_economy_flags_all_four_hazards() {
    let prog = compile(VULNERABLE_ECONOMY_SRC);
    let report = audit_economy(&prog, EconomyConfig::default(), &EconomyOverrides::default())
        .expect("economy audit succeeds");

    assert!(!report.truncated);
    assert!(!report.overall_pass, "vulnerable economy must fail audit");
    assert!(report.tracked_resources.contains(&"crowns".to_string()));

    // 1. Spend-softlock (BuyLuxury or BuyTrinket spending below 6 crowns, or post-PONR crossing).
    assert!(
        !report.spend_softlocks.is_empty(),
        "expected spend-softlock or post-PONR trap finding"
    );
    assert!(
        report.spend_softlocks.iter().all(|f| f.trace_replayed),
        "every spend-softlock witness must pass kernel replay verification"
    );
    assert!(
        report
            .spend_softlocks
            .iter()
            .any(|f| f.resource == "crowns" && f.target == "reachable:AllySaved"),
        "expected crowns spend-softlock for AllySaved, got: {:?}",
        report.spend_softlocks
    );

    // 2. Irrecoverable key-item disposal (`SellSilverSeal` permanently loses `inv::SilverSeal`).
    let seal_loss = report
        .disposable_key_items
        .iter()
        .find(|f| f.item == "inv::SilverSeal" && f.transition.contains("SellSilverSeal"))
        .expect("expected irrecoverable disposal finding for inv::SilverSeal via SellSilverSeal");
    assert!(seal_loss.trace_replayed);
    assert!(
        seal_loss
            .lost_consumers
            .iter()
            .any(|c| c == "nav:Sanctum->Vault"),
        "expected nav:Sanctum->Vault in lost_consumers, got: {:?}",
        seal_loss.lost_consumers
    );

    // 3. 2-step buy/sell positive-delta arbitrage cycle (`BuyTrinket` -> `SellTrinket`, +1 crown).
    let arb = report
        .arbitrage_cycles
        .iter()
        .find(|c| {
            c.cycle_actions.len() == 2
                && c.cycle_actions.iter().any(|a| a.contains("BuyTrinket"))
                && c.cycle_actions.iter().any(|a| a.contains("SellTrinket"))
        })
        .expect("expected 2-step BuyTrinket -> SellTrinket arbitrage cycle");
    assert!(arb.trace_replayed);
    assert_eq!(arb.resource_deltas.len(), 1);
    assert_eq!(arb.resource_deltas[0].resource, "crowns");
    assert_eq!(arb.resource_deltas[0].delta, 1);

    // 4. Prepared-loadout coverage (`UnlockRune` has fallback via SideAlley; `MendingLight` mandatory for AllySaved).
    let loadout = report
        .loadouts
        .iter()
        .find(|l| l.var_name == "prepared")
        .expect("expected auto-detected loadout `prepared`");
    let unlock_gate = loadout
        .gates
        .iter()
        .find(|g| g.ability == "UnlockRune" && g.gate == "nav:Market->Sanctum")
        .expect("expected nav:Market->Sanctum gate for UnlockRune");
    assert!(
        unlock_gate.has_fallback,
        "UnlockRune nav gate should have fallback via SideAlley"
    );
    let mending_gate = loadout
        .gates
        .iter()
        .find(|g| g.ability == "MendingLight" && g.gate == "action:RescueAlly")
        .expect("expected action:RescueAlly gate for MendingLight");
    assert!(
        !mending_gate.has_fallback,
        "MendingLight should be flagged as mandatory for AllySaved"
    );
    assert!(
        mending_gate
            .blocked_targets
            .contains(&"reachable:AllySaved".to_string())
    );
}

#[test]
fn fixed_economy_passes_cleanly_including_legitimate_key_use() {
    let prog = compile(FIXED_ECONOMY_SRC);
    let report = audit_economy(
        &prog,
        EconomyConfig {
            max_states: 100_000,
            strict: true,
        },
        &EconomyOverrides::default(),
    )
    .expect("economy audit succeeds");

    assert!(!report.truncated);
    assert!(
        report.spend_softlocks.is_empty(),
        "expected 0 spend-softlocks in fixed economy, got: {:?}",
        report.spend_softlocks
    );
    assert!(
        report.disposable_key_items.is_empty(),
        "expected 0 disposable key items (buyback + legitimate IronKey use), got: {:?}",
        report.disposable_key_items
    );
    assert!(
        report.arbitrage_cycles.is_empty(),
        "expected 0 arbitrage cycles with buy 5 / sell 4, got: {:?}",
        report.arbitrage_cycles
    );
    let loadout = report
        .loadouts
        .iter()
        .find(|l| l.var_name == "prepared")
        .expect("expected `prepared` loadout audit");
    assert!(
        loadout.gates.iter().all(|g| g.has_fallback),
        "all loadout gates in fixed economy should have fallback paths, got: {:?}",
        loadout.gates
    );
    assert!(report.overall_pass, "fixed economy must pass strict audit");
}

#[test]
fn post_ponr_supply_trap_distinguished_from_direct_spend_softlock() {
    // Player starts with 4 crowns before Gate. Spending 2 at Market is NOT immediately fatal
    // because a one-time pre-gate bounty (+2 crowns) can recover the 4 crowns.
    // However, crossing `CrossPonr` (PONR) with only 2 crowns permanently locks out `RescueAlly`
    // (which requires 4 crowns inside Sanctum), whereas crossing with 4 crowns stays in EF(ally_saved)!
    let src = r#"
region Market, Sanctum;

state {
    loc: region = Market;
    crowns: int[0..6] = 4;
    spent: bool = false;
    bounty_taken: bool = false;
    crossed: bool = false;
    ally_saved: bool = false;
}

navmap {
    edge Market -> Sanctum when crossed;
}

action BuyTrifle() {
    requires at(Market) && !crossed && !spent && crowns >= 2;
    modifies crowns, spent;
    crowns -= 2;
    spent = true;
}

action ClaimBounty() {
    requires at(Market) && !crossed && !bounty_taken && crowns <= 4;
    modifies crowns, bounty_taken;
    crowns += 2;
    bounty_taken = true;
}

action CrossPonr() {
    requires at(Market) && !crossed;
    modifies crossed;
    crossed = true;
}

action RescueAlly() {
    requires at(Sanctum) && !ally_saved && crowns >= 4;
    modifies crowns, ally_saved;
    crowns -= 4;
    ally_saved = true;
}

reachable AllySaved: ally_saved;
"#;
    let prog = compile(src);
    let report = audit_economy(&prog, EconomyConfig::default(), &EconomyOverrides::default())
        .expect("audit succeeds");

    assert!(!report.overall_pass);
    let ponr = report
        .spend_softlocks
        .iter()
        .find(|f| f.kind == SpendSoftlockKind::PostPonrSupplyTrap)
        .expect("expected PostPonrSupplyTrap on CrossPonr");
    assert_eq!(ponr.resource, "crowns");
    assert_eq!(ponr.resource_before, 2);
    assert_eq!(ponr.min_surviving_resource, Some(4));
    assert!(ponr.transition.contains("CrossPonr"));
    assert!(ponr.trace_replayed);

    // Negative control: crossing a PONR without a non-resource quest flag (`has_sigil`) must NOT
    // be falsely flagged as a `crowns` PostPonrSupplyTrap.
    let non_resource_ponr_src = r#"
region Market, Sanctum;

state {
    loc: region = Market;
    crowns: int[0..6] = 2;
    has_sigil: bool = false;
    crossed: bool = false;
    ritual_done: bool = false;
}

navmap {
    edge Market -> Sanctum when crossed;
}

action EarnCrowns() {
    requires at(Market) && !crossed && crowns == 2;
    modifies crowns;
    crowns = 4;
}

action TakeSigil() {
    requires at(Market) && !crossed && !has_sigil;
    modifies has_sigil;
    has_sigil = true;
}

action CrossPonr() {
    requires at(Market) && !crossed;
    modifies crossed;
    crossed = true;
}

action PerformRitual() {
    requires at(Sanctum) && !ritual_done && has_sigil;
    modifies ritual_done;
    ritual_done = true;
}

reachable RitualDone: ritual_done;
"#;
    let prog_neg = compile(non_resource_ponr_src);
    let rep_neg = audit_economy(&prog_neg, EconomyConfig::default(), &EconomyOverrides::default())
        .expect("audit succeeds");
    assert!(
        rep_neg.spend_softlocks.is_empty(),
        "non-resource PONR lockout must not be falsely attributed to crowns, got: {:?}",
        rep_neg.spend_softlocks
    );
}

#[test]
fn clock_bounded_work_is_not_arbitrage_and_truncation_fails_closed() {
    // Bounded-day job earns crowns while advancing a finite clock: NOT infinite arbitrage.
    let bounded_src = r#"
state {
    crowns: int[0..20] = 0;
    goal_paid: bool = false;
}

clock TownClock {
    days: 1..3;
    slots_per_day: 2;
};

action WorkShift() {
    requires !deadline_passed(TownClock) && crowns <= 18;
    modifies crowns, TownClock;
    crowns += 2;
    tick(TownClock, 1);
}

action PayDebt() {
    requires crowns >= 4 && !goal_paid;
    modifies crowns, goal_paid;
    crowns -= 4;
    goal_paid = true;
}

reachable DebtPaid: goal_paid;
"#;
    let prog = compile(bounded_src);
    let report = audit_economy(&prog, EconomyConfig::default(), &EconomyOverrides::default())
        .expect("audit succeeds");
    assert!(!report.truncated);
    assert!(
        report.arbitrage_cycles.is_empty(),
        "clock-bounded work shift must NOT be flagged as infinite arbitrage, got: {:?}",
        report.arbitrage_cycles
    );
    assert!(report.overall_pass);

    // Fail-closed truncation check (I-Econ6).
    let trunc = audit_economy(
        &prog,
        EconomyConfig {
            max_states: 2,
            strict: false,
        },
        &EconomyOverrides::default(),
    )
    .expect("audit returns truncated report");
    assert!(trunc.truncated);
    assert!(!trunc.overall_pass, "truncated audit must fail closed");
}
