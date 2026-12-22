# Chapter 2: Catching Softlocks Before Players Do

In Chapter 1, `reachable CanLightBeacon: EF beacon_lit;` checked whether **at least one** winning path exists. That's useful, yet it misses the nastiest bug in adventure games: a world that **is** winnable if you play carefully, and silently unwinnable if you make one wrong purchase early on.

Let's add a coin purse, a brass spyglass sold on the pier, and a key sold at the gatehouse.

---

## The Buggy Version

Open [`examples/tutorial/02_softlock_bug.jaq`](../../examples/tutorial/02_softlock_bug.jaq):

```text
region Pier, Gatehouse, LanternRoom;

state {
    loc: region = Pier;
    coins: int[0..10] = 5;
    has_spyglass: bool = false;
    has_key: bool = false;
    beacon_lit: bool = false;
}

navmap {
    edge Pier <-> Gatehouse;
    edge Gatehouse <-> LanternRoom when has_key;
}

action BuySpyglass() {
    requires at(Pier) && !has_spyglass && coins >= 5;
    modifies coins, has_spyglass;
    coins -= 5;
    has_spyglass = true;
}

action BuyLanternKey() {
    requires at(Gatehouse) && !has_key && coins >= 5;
    modifies coins, has_key;
    coins -= 5;
    has_key = true;
}

action LightBeacon() {
    requires at(LanternRoom) && !beacon_lit;
    modifies beacon_lit;
    beacon_lit = true;
}

invariant CoinsStayValid: coins >= 0;
reachable CanLightBeacon: EF beacon_lit;
no_softlock AlwaysWinnable: AG (!beacon_lit => EF beacon_lit);
```

Notice two new pieces of syntax:

- **`coins: int[0..10] = 5;`** declares a bounded integer starting at `5`. If any action ever tries to push `coins` below `0` or above `10`, JaquayScript flags an out-of-bounds contract error.
- **`no_softlock AlwaysWinnable: AG (!beacon_lit => EF beacon_lit);`** adds an anti-softlock rule. Read `AG` as **Always Globally** ("in every reachable state"). Read the whole line as: *"In every reachable state, if the beacon isn't lit yet, there must still exist a future path that lights it."*

Run the checker:

```bash
cargo run --offline --bin jaquay -- check examples/tutorial/02_softlock_bug.jaq
```

Look closely at what passes and what fails:

```text
=== JaquayScript Verification Report: examples/tutorial/02_softlock_bug.jaq ===
State space: 10 reachable states, 15 transitions (max_states: 100000, truncated: false)
Assumptions: none (0 `assume` statements)

[PASS] CoinsStayValid         (invariant) — held across all 10 reachable states
[PASS] CanLightBeacon         (reachable) — witness found in 4 step(s) (state #7)
  Witness trace (kernel replay verified: true):
     0. <init>                           => loc=Pier, coins=5, has_spyglass=false, has_key=false, beacon_lit=false
     1. Move(Pier->Gatehouse)            => loc=Gatehouse, coins=5, has_spyglass=false, has_key=false, beacon_lit=false
     2. BuyLanternKey                    => loc=Gatehouse, coins=0, has_spyglass=false, has_key=true, beacon_lit=false
     3. Move(Gatehouse->LanternRoom)     => loc=LanternRoom, coins=0, has_spyglass=false, has_key=true, beacon_lit=false
     4. LightBeacon                      => loc=LanternRoom, coins=0, has_spyglass=false, has_key=true, beacon_lit=true
[FAIL] AlwaysWinnable         (no_softlock) — SOFTLOCK DETECTED at state #2 (loc=Pier, coins=0, has_spyglass=true, has_key=false, beacon_lit=false) — no valid path to goal remains!
  Counterexample trace (kernel replay verified: true):
     0. <init>                           => loc=Pier, coins=5, has_spyglass=false, has_key=false, beacon_lit=false
     1. BuySpyglass                      => loc=Pier, coins=0, has_spyglass=true, has_key=false, beacon_lit=false
[INFO] Dialogue coverage: every dialogue node is reachable
[INFO] Action coverage: every action/branch is reachable
[INFO] Choice coverage: every dialogue choice is reachable

OVERALL VERDICT: [FAIL] One or more properties failed or exploration was bounded.
```

`CanLightBeacon` passed! A happy-path QA script that skips the spyglass would have reported the level as working fine. `AlwaysWinnable` caught the trap immediately: after step 1 (`BuySpyglass`), the player can still walk back and forth between `Pier` and `Gatehouse` forever, with `0` coins and no way to buy the key.

---

## Fixing the Softlock

In a real game, you have several design options: make the spyglass cheaper and start the player with enough coins, let the player sell items back, or add a way to earn coins on the pier.

Open [`examples/tutorial/02_softlock_fixed.jaq`](../../examples/tutorial/02_softlock_fixed.jaq). Here we lower the spyglass to `3` coins and add a repeatable pier chore so a broke player can always recover:

```text
action BuySpyglass() {
    requires at(Pier) && !has_spyglass && coins >= 3;
    modifies coins, has_spyglass;
    coins -= 3;
    has_spyglass = true;
}

action HaulCrabPots() {
    requires at(Pier) && coins < 5;
    modifies coins;
    coins +|= 5;
}
```

Look at the operator `+|=` on `coins +|= 5;`. That's **saturating addition**: it adds `5` and clamps at the variable's upper bound (`10`) instead of crashing with an overflow error. (Regular `+=` fails closed on overflow, which is handy when exceeding a cap is a bug.)

Check the fixed version:

```bash
cargo run --offline --bin jaquay -- check examples/tutorial/02_softlock_fixed.jaq
```

```text
=== JaquayScript Verification Report: examples/tutorial/02_softlock_fixed.jaq ===
State space: 30 reachable states, 52 transitions (max_states: 100000, truncated: false)
Assumptions: none (0 `assume` statements)

[PASS] CoinsStayValid         (invariant) — held across all 30 reachable states
[PASS] CanLightBeacon         (reachable) — witness found in 4 step(s) (state #10)
  Witness trace (kernel replay verified: true):
     0. <init>                           => loc=Pier, coins=5, has_spyglass=false, has_key=false, beacon_lit=false
     1. Move(Pier->Gatehouse)            => loc=Gatehouse, coins=5, has_spyglass=false, has_key=false, beacon_lit=false
     2. BuyLanternKey                    => loc=Gatehouse, coins=0, has_spyglass=false, has_key=true, beacon_lit=false
     3. Move(Gatehouse->LanternRoom)     => loc=LanternRoom, coins=0, has_spyglass=false, has_key=true, beacon_lit=false
     4. LightBeacon                      => loc=LanternRoom, coins=0, has_spyglass=false, has_key=true, beacon_lit=true
[PASS] AlwaysWinnable         (no_softlock) — verified across all 30 reachable states
[INFO] Dialogue coverage: every dialogue node is reachable
[INFO] Action coverage: every action/branch is reachable
[INFO] Choice coverage: every dialogue choice is reachable

OVERALL VERDICT: [PASS] All contracts, invariants, CTL/anti-softlock, and temporal properties verified.
```

All 30 reachable states now have a valid path to lighting the beacon, regardless of whether the player buys the spyglass first, hauls crab pots once, or wanders around the pier.

Next, we'll replace the bare `BuyLanternKey` action with a real character conversation written directly inside the `.jaq` file.

Continue to [Chapter 3: Writing Dialogue From Scratch](03-dialogue-from-scratch.md).
