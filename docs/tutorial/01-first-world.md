# Chapter 1: Your First World

Let's build the smallest playable version of **The Saltmarsh Lighthouse**: three connected locations, a key lying on the pier, a locked lantern room, and a beacon to light.

Open [`examples/tutorial/01_first_world.jaq`](../../examples/tutorial/01_first_world.jaq) (or read it right here):

```text
region Pier, Gatehouse, LanternRoom;

state {
    loc: region = Pier;
    has_key: bool = false;
    beacon_lit: bool = false;
}

navmap {
    edge Pier <-> Gatehouse;
    edge Gatehouse <-> LanternRoom when has_key;
}

action PickUpKey() {
    requires at(Pier) && !has_key;
    modifies has_key;
    has_key = true;
}

action LightBeacon() {
    requires at(LanternRoom) && !beacon_lit;
    modifies beacon_lit;
    beacon_lit = true;
}

// Safety rule: you can never stand in LanternRoom without holding the key.
invariant LanternNeedsKey: at(LanternRoom) => has_key;

// Reachability check: there is at least one way to light the beacon.
reachable CanLightBeacon: EF beacon_lit;
```

Run the checker on it:

```bash
cargo run --offline --bin jaquay -- check examples/tutorial/01_first_world.jaq
```

You should see:

```text
=== JaquayScript Verification Report: examples/tutorial/01_first_world.jaq ===
State space: 8 reachable states, 12 transitions (max_states: 100000, truncated: false)
Assumptions: none (0 `assume` statements)

[PASS] LanternNeedsKey        (invariant) — held across all 8 reachable states
[PASS] CanLightBeacon         (reachable) — witness found in 4 step(s) (state #5)
  Witness trace (kernel replay verified: true):
     0. <init>                           => loc=Pier, has_key=false, beacon_lit=false
     1. PickUpKey                        => loc=Pier, has_key=true, beacon_lit=false
     2. Move(Pier->Gatehouse)            => loc=Gatehouse, has_key=true, beacon_lit=false
     3. Move(Gatehouse->LanternRoom)     => loc=LanternRoom, has_key=true, beacon_lit=false
     4. LightBeacon                      => loc=LanternRoom, has_key=true, beacon_lit=true
[INFO] Dialogue coverage: every dialogue node is reachable
[INFO] Action coverage: every action/branch is reachable
[INFO] Choice coverage: every dialogue choice is reachable

OVERALL VERDICT: [PASS] All contracts, invariants, CTL/anti-softlock, and temporal properties verified.
```

That's a complete, verified world in 30 lines. Let's unpack each block.

---

## Regions and `navmap` (Where the Player Can Go)

```text
region Pier, Gatehouse, LanternRoom;

navmap {
    edge Pier <-> Gatehouse;
    edge Gatehouse <-> LanternRoom when has_key;
}
```

`region` declares the named places in your world. `navmap` connects them with paths:

- `edge Pier <-> Gatehouse;` is a two-way path. You can walk from `Pier` to `Gatehouse` and back. (Use `->` instead of `<->` for a one-way drop or locked chute.)
- `when has_key` puts a condition on the edge. Until `has_key` is `true`, the checker (and your live game runtime) won't let the player walk into `LanternRoom`.

You don't need to write separate `WalkToGatehouse` actions. Whenever a `state` block has a `region` variable (`loc: region = Pier;`), JaquayScript generates `Move(A->B)` transitions automatically from the `navmap`.

---

## `state` (What the Game Remembers)

```text
state {
    loc: region = Pier;
    has_key: bool = false;
    beacon_lit: bool = false;
}
```

Every piece of game memory lives in `state` with a type and a starting value. Because every type in JaquayScript has a finite set of possible values (booleans, enums, regions, and bounded integers like `int[0..10]`), the checker can map out every reachable combination instead of guessing from random playtests.

Here there are 3 rooms, 2 values for `has_key`, and 2 values for `beacon_lit` (12 theoretical combinations). Only **8** are actually reachable, because the player can never enter `LanternRoom` while `has_key` is `false`.

---

## `action` (What the Player Can Do)

```text
action PickUpKey() {
    requires at(Pier) && !has_key;
    modifies has_key;
    has_key = true;
}
```

An `action` describes something the player can do outside dialogue:

- `requires` is the precondition. `at(Pier)` checks the player's current region, and `!has_key` means "doesn't already hold the key".
- `modifies` lists every variable this action is allowed to change. If you forget to list a variable and try to assign to it, JaquayScript refuses to compile. That rule prevents accidental side effects as your script grows.
- The body updates state (`has_key = true;`).

---

## Your First Two Checks

```text
invariant LanternNeedsKey: at(LanternRoom) => has_key;
reachable CanLightBeacon: EF beacon_lit;
```

Here's how to read those two lines in plain English:

1. **`invariant`** checks a rule on **every reachable state**. The arrow `=>` means "implies" ("if the left side is true, the right side must be true"). So `at(LanternRoom) => has_key` says: "whenever the player is in `LanternRoom`, `has_key` must be `true`."
2. **`reachable`** checks that at least one playthrough can hit a goal. The letters `EF` stand for **Exists a Future** ("there is some sequence of moves that reaches `beacon_lit == true`"). When it passes, JaquayScript prints the shortest playthrough (the **witness trace**) so you can verify the path makes sense.

JaquayScript also checks coverage automatically with no extra rules needed. Notice the `[INFO]` lines at the bottom of the report: it confirmed every action in the file is actually reachable.

---

## Try Breaking It

Before moving on, make one small mental check (or edit a copy of the file):

1. Delete `when has_key` from `edge Gatehouse <-> LanternRoom;`. Run `jaquay check`. `LanternNeedsKey` immediately fails and prints a 2-step counterexample (`Pier -> Gatehouse -> LanternRoom`) with `has_key=false`.
2. Change `requires at(Pier) && !has_key;` to `requires at(LanternRoom) && !has_key;`. Run `jaquay check`. Now `CanLightBeacon` fails, and JaquayScript warns that both `PickUpKey` and `LightBeacon` are unreachable dead content.

Next, we'll add money and a tempting optional purchase, and watch JaquayScript catch a bug that `reachable` alone would miss.

Continue to [Chapter 2: Catching Softlocks Before Players Do](02-catching-softlocks.md).
