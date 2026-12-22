# Chapter 6: Casts, Clocks, and World Phases

Big RPG worlds rarely sit still while the player roams. Companions travel in your party and chime in during scenes. Players attack or anger an important NPC. A day-and-night clock ticks forward as actions take time. Later in the story, a world event permanently floods or seals off an earlier area.

Every one of those mechanics is a notorious source of broken quests. JaquayScript gives each one a first-class declaration and a matching check.

---

## Catching a Killable-NPC Softlock

Open [`examples/tutorial/06_living_world_bug.jaq`](../../examples/tutorial/06_living_world_bug.jaq). It declares:

- A world phase (`phase storm { Calm, Squall, Gale };`) that closes the `Breakwater` once `storm >= Gale`.
- A two-day tide clock (`clock Tide { days: 1..2; slots_per_day: 4; init_day: 1; init_slot: 0; fatigue_limit: 6; };`).
- Two actors: a killable questgiver `Keeper` stationed at the `Gatehouse`, and a companion `Maren` traveling in the player's party (`companion: true; in_party: true;`) who chimes in via `<<interject Maren when storm >= Squall>>`.

At the bottom, we ask JaquayScript to simulate a chaotic player who kills or turns hostile any killable NPC anywhere in the world:

```text
failsafe_completable KeeperFailsafe:
    goal (beacon_lit)
    unless (beacon_lit || deadline_passed(Tide))
    adversary (Dead, Hostile)
    strike (anywhere)
    max_kills 1;
```

Run `jaquay check` on the buggy version:

```bash
cargo run --offline --bin jaquay -- check examples/tutorial/06_living_world_bug.jaq
```

```text
[FAIL] KeeperFailsafe         (failsafe_completable) — killable-NPC single point(s) of failure: [Keeper] (0 safe, 0 unknown)
  Counterexample trace (kernel replay verified: true):
     0. <init>                           => loc=Pier, has_key=false, saw_buoy=false, beacon_lit=false, Keeper.status=Alive, ...
     1. __adv_Dead_Keeper                => loc=Pier, has_key=false, saw_buoy=false, beacon_lit=false, Keeper.status=Dead, ...
```

Because `AskKeeperForKey` requires `present(Keeper)` and there's no backup way to obtain the key, killing `Keeper` breaks the main objective immediately.

---

## Adding a Failsafe, Clock Checks, and Intentional Lockouts

Open [`examples/tutorial/06_living_world.jaq`](../../examples/tutorial/06_living_world.jaq). To fix the single point of failure, we add an explicit fallback action `PrySpareKey()` (plus a normal `AttackKeeper()` action so players can take that route directly):

```text
// Failsafe: if the Keeper is dead or hostile, pry the spare key out of the gatehouse desk.
action PrySpareKey() {
    requires at(Gatehouse) && !alive(Keeper) && !has_key && !beacon_lit && !deadline_passed(Tide);
    modifies has_key;
    has_key = true;
}
```

Then we verify all four living-world rules together:

```text
invariant NeverExhausted: !exhausted(Tide);
rest_safe CanAlwaysRest: clock Tide unless (beacon_lit || deadline_passed(Tide));
deadline_feasible LightBeforeHighTide: target (beacon_lit) before Tide;
missable_after(storm >= Gale) strict TalkBreakwaterWatch unless (beacon_lit || deadline_passed(Tide));
failsafe_completable KeeperFailsafe:
    goal (beacon_lit)
    unless (beacon_lit || deadline_passed(Tide))
    adversary (Dead, Hostile)
    strike (anywhere)
    max_kills 1;
```

What each check proves:

- **`rest_safe`:** From any unfinished state on `Tide`, the player can always reach a valid `rest(Tide, ...)` action before hitting fatal exhaustion.
- **`deadline_feasible`:** The player can reach `beacon_lit` before the clock runs out, and the report prints the exact remaining slot slack.
- **`missable_after(storm >= Gale) strict TalkBreakwaterWatch`:** Separates *intentional* lockouts from accidental bugs. It proves `TalkBreakwaterWatch` is reachable before the gale hits, stays available until `storm >= Gale` (zero accidental early lockouts), and closes cleanly once the gale arrives.
- **`failsafe_completable`:** Proves the quest stays winnable even if an adversary kills or turns hostile `Keeper`.

Run `jaquay check` on the fixed file:

```bash
cargo run --offline --bin jaquay -- check examples/tutorial/06_living_world.jaq
```

```text
=== JaquayScript Verification Report: examples/tutorial/06_living_world.jaq ===
State space: 1580 reachable states, 3168 transitions (max_states: 100000, truncated: false)
Assumptions: none (0 `assume` statements)

[PASS] NeverExhausted         (invariant) — held across all 1580 reachable states
[PASS] CanAlwaysRest          (rest_safe) — verified anti-starvation on clock 'Tide' across all 1580 reachable states
[PASS] LightBeforeHighTide    (deadline_feasible) — reachable before clock 'Tide' deadline at elapsed slot 0 (slack: 7 slot(s) remaining)
...
[PASS] TalkBreakwaterWatch    (missable_after) — reachable before lockout, zero accidental pre-window lockouts, and cleanly closed afterward
[PASS] KeeperFailsafe         (failsafe_completable) — verified failsafe-completable across 1 actor(s): [Keeper]
[INFO] Dialogue coverage: every dialogue node is reachable
[INFO] Action coverage: every action/branch is reachable
[INFO] Choice coverage: every dialogue choice is reachable

OVERALL VERDICT: [PASS] All contracts, invariants, CTL/anti-softlock, and temporal properties verified.
```

---

## Checking Playthrough Coverage (`jaquay runs`)

Suppose a player wants to see both `SawBuoy` (before the gale closes the breakwater) and `BeaconLit` in a single run. `jaquay runs` checks whether your tagged milestones conflict and calculates the exact minimum number of playthroughs needed to see everything:

```bash
cargo run --offline --bin jaquay -- runs examples/tutorial/06_living_world.jaq
```

```text
=== JaquayScript Minimum-Playthrough & Mutual-Exclusivity Analysis: examples/tutorial/06_living_world.jaq ===
States: 1580 | Truncated: false | Reachable targets: 2/2

Mutual-exclusivity conflict graph: 0 conflicts (all reachable pairs are co-reachable).

Minimum playthroughs for 100% reachable coverage: 1 (exact, conflict clique lower bound: 1)
  Run #1 [2 target(s): SawBuoy, BeaconLit] (verified): Move(Pier->Breakwater) -> Talk(TalkBreakwaterWatch) -> Move(Breakwater->Pier) -> Move(Pier->Gatehouse) -> Talk(AskKeeperForKey) -> Move(Gatehouse->LanternRoom) -> LightBeacon
```

In a larger RPG with mutually exclusive faction endings, `jaquay runs` tells your QA team the exact minimum playthrough count (say, `3` runs) and prints a verified walkthrough for each run.

In the final chapter, we'll split our script across files, slice away cosmetic variables for faster checking, playtest interactively with `jaquay sim`, export translator spreadsheets, and generate Rust code for a real game engine.

Continue to [Chapter 7: Growing a Real Project & Embedding It](07-scaling-and-embedding.md).
