# Chapter 3: Writing Dialogue From Scratch

Up to now, the player interacted with the lighthouse using abstract `action` blocks. Real RPGs and adventure games run half their logic inside conversations.

JaquayScript puts dialogue nodes right next to your `state` and `navmap` in the same `.jaq` file. The syntax borrows Yarn Spinner's clean plain-text style (`title:`, `---`, `===`, `->`), and you don't need to have seen Yarn Spinner before to pick it up in two minutes.

---

## Anatomy of a Dialogue Node

Open [`examples/tutorial/03_dialogue.jaq`](../../examples/tutorial/03_dialogue.jaq):

```text
region Pier, Gatehouse, LanternRoom;

state {
    loc: region = Pier;
    coins: int[0..10] = 5;
    has_key: bool = false;
    knows_signal: bool = false;
    beacon_lit: bool = false;
}

navmap {
    edge Pier <-> Gatehouse;
    edge Gatehouse <-> LanternRoom when has_key;
}

title: HarborKeeper
location: Gatehouse
requires: !beacon_lit
modifies: coins, has_key, knows_signal
---
Keeper: Fog's rolling in thick tonight. #line:tut3_01
-> Buy the lantern key (5 coins) <<if coins >= 5 && !has_key>> <<once>>
    <<set coins -= 5>>
    <<set has_key = true>>
    Keeper: Keep it dry. The lock sticks in salt air. #line:tut3_02
-> Ask about the old fog code <<if !knows_signal>> <<once>>
    <<detour FogCodeLore>>
-> Leave
    Keeper: Mind the steps. #line:tut3_03
===

title: FogCodeLore
modifies: knows_signal
---
Keeper: Three short flashes mean the reef is clear. Two mean stay out. #line:tut3_04
<<set knows_signal = true>>
<<return>>
===

action LightBeacon() {
    requires at(LanternRoom) && !beacon_lit;
    modifies beacon_lit;
    beacon_lit = true;
}

reachable CanHearLore: EF visited(FogCodeLore);
reachable CanLightBeacon: EF beacon_lit;
no_softlock AlwaysWinnable: AG (!beacon_lit => EF beacon_lit);
```

Here's what each piece does:

- **Header (`title:` down to `---`):**
  - `title: HarborKeeper` names the conversation node.
  - `location: Gatehouse` places this NPC in the gatehouse, so the player can only start `Talk(HarborKeeper)` while standing there.
  - `requires: !beacon_lit` hides the conversation once the beacon is lit.
  - `modifies: coins, has_key, knows_signal` lists every state variable this node (and any node it jumps or detours into) can edit.
- **Spoken lines:** `Keeper: Fog's rolling in thick tonight. #line:tut3_01`. The `#line:tut3_01` tag is an optional localization ID that `jaquay strings` exports for translators.
- **Choices (`->`):** Every line starting with `->` is an option the player can click. Indented lines beneath it run only when that option is picked.
  - `<<if coins >= 5 && !has_key>>` hides the choice unless the condition holds.
  - `<<once>>` crosses the choice off automatically after the player picks it once.
- **State updates (`<<set ...>>`):** Runs the exact same expression language as `action` blocks.
- **Sub-conversations (`<<detour FogCodeLore>>` and `<<return>>`):** Temporarily branches into `FogCodeLore`, runs its lines, and returns to `HarborKeeper` when it hits `<<return>>`. (Use `<<jump OtherNode>>` when you want to move permanently without coming back.)
- **End marker (`===`):** Closes the node.

Run the checker on it:

```bash
cargo run --offline --bin jaquay -- check examples/tutorial/03_dialogue.jaq
```

```text
=== JaquayScript Verification Report: examples/tutorial/03_dialogue.jaq ===
State space: 20 reachable states, 34 transitions (max_states: 100000, truncated: false)
Assumptions: none (0 `assume` statements)

[PASS] CanHearLore            (reachable) — witness found in 3 step(s) (state #4)
  Witness trace (kernel replay verified: true):
     0. <init>                           => loc=Pier, coins=5, has_key=false, knows_signal=false, beacon_lit=false
     1. Move(Pier->Gatehouse)            => loc=Gatehouse, coins=5, has_key=false, knows_signal=false, beacon_lit=false
     2. Talk(HarborKeeper)               => loc=Gatehouse, coins=5, has_key=false, knows_signal=false, beacon_lit=false, dialogue=HarborKeeper@pc1
     3. Choose(HarborKeeper: "Ask about the old fog code") => loc=Gatehouse, coins=5, has_key=false, knows_signal=true, beacon_lit=false
[PASS] CanLightBeacon         (reachable) — witness found in 5 step(s) (state #10)
  Witness trace (kernel replay verified: true):
     0. <init>                           => loc=Pier, coins=5, has_key=false, knows_signal=false, beacon_lit=false
     1. Move(Pier->Gatehouse)            => loc=Gatehouse, coins=5, has_key=false, knows_signal=false, beacon_lit=false
     2. Talk(HarborKeeper)               => loc=Gatehouse, coins=5, has_key=false, knows_signal=false, beacon_lit=false, dialogue=HarborKeeper@pc1
     3. Choose(HarborKeeper: "Buy the lantern key (5 coins)") => loc=Gatehouse, coins=0, has_key=true, knows_signal=false, beacon_lit=false
     4. Move(Gatehouse->LanternRoom)     => loc=LanternRoom, coins=0, has_key=true, knows_signal=false, beacon_lit=false
     5. LightBeacon                      => loc=LanternRoom, coins=0, has_key=true, knows_signal=false, beacon_lit=true
[PASS] AlwaysWinnable         (no_softlock) — verified across all 20 reachable states
[INFO] Dialogue coverage: every dialogue node is reachable
[INFO] Action coverage: every action/branch is reachable
[INFO] Choice coverage: every dialogue choice is reachable

OVERALL VERDICT: [PASS] All contracts, invariants, CTL/anti-softlock, and temporal properties verified.
```

Look at step 2 and step 3 in the trace: the checker steps *inside* the conversation (`Talk(HarborKeeper)`), pauses at the player menu (`dialogue=HarborKeeper@pc1`), and checks every enabled choice (`Choose(...)`) alongside every map move and action. And `visited(FogCodeLore)` lets you write rules about whether a player has ever reached a specific conversation node.

---

## Catching Dead Choices Automatically

Writers change numbers all the time. Suppose someone raises the lantern key price in `HarborKeeper` from `5` to `8` coins, forgetting that the player starts with `5` coins and has no way to earn more.

That's [`examples/tutorial/03_dead_branch_bug.jaq`](../../examples/tutorial/03_dead_branch_bug.jaq):

```text
// BUG: player starts with 5 coins and has no way to earn more!
-> Buy the lantern key (8 coins) <<if coins >= 8 && !has_key>> <<once>>
```

Run `jaquay check`:

```bash
cargo run --offline --bin jaquay -- check examples/tutorial/03_dead_branch_bug.jaq
```

```text
=== JaquayScript Verification Report: examples/tutorial/03_dead_branch_bug.jaq ===
State space: 3 reachable states, 4 transitions (max_states: 100000, truncated: false)
Assumptions: none (0 `assume` statements)

[FAIL] AlwaysWinnable         (no_softlock) — SOFTLOCK DETECTED at state #0 (loc=Pier, coins=5, has_key=false, beacon_lit=false) — no valid path to goal remains!
  Counterexample trace (kernel replay verified: true):
     0. <init>                           => loc=Pier, coins=5, has_key=false, beacon_lit=false
[INFO] Dialogue coverage: every dialogue node is reachable
[WARN] Unreachable actions (1): LightBeacon (dead content; diagnostic only)
[WARN] Unreachable dialogue choices (1): HarborKeeper -> Buy the lantern key (8 coins) (dead content; diagnostic only)

OVERALL VERDICT: [FAIL] One or more properties failed or exploration was bounded.
```

Even if the broken choice had been optional lore instead of the main quest key, JaquayScript still prints `[WARN] Unreachable dialogue choices (1): HarborKeeper -> Buy the lantern key (8 coins)`. Dead dialogue choices and orphaned nodes surface the moment you save the file, before voice actors record them or translators bill you for them.

Next, we'll tackle a subtler narrative bug: choices that are reachable, pass every softlock check, and still disappoint players because two big branches collapse into the exact same scene.

Continue to [Chapter 4: Making Choices Matter](04-meaningful-choices.md).
