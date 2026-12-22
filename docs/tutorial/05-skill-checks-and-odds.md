# Chapter 5: Skill Checks, Dice, and Odds

Many narrative RPGs add dice rolls and character stats to conversations. That creates two classic authoring headaches:

1. **Failed-roll softlocks:** If the player fails every dice roll, can they still finish the scene?
2. **Build starvation:** If you ship a `Diplomat` archetype and a `Tinkerer` archetype, do both builds actually get passive reactions and a real path to the ending?

JaquayScript models skill checks directly inside dialogue nodes and calculates exact win probabilities instead of running guesswork Monte Carlo loops.

---

## Red Checks, White Checks, and Passive Voices

Open [`examples/tutorial/05_skill_checks.jaq`](../../examples/tutorial/05_skill_checks.jaq). We add two stats (`persuasion` and `craft`), two starting character builds (`Diplomat` and `Tinkerer`), a `Boathouse` holding an oiled file and a lock diagram, and a skill-check conversation at `GatehouseDoor`:

```text
build Diplomat {
    persuasion = 4,
    craft = 1,
};

build Tinkerer {
    persuasion = 1,
    craft = 4,
};
```

```text
title: GatehouseDoor
location: Gatehouse
requires: !has_key && !beacon_lit
modifies: has_key
---
<<passive Craft when craft >= 4>>
Craft: Sea salt ate the brass pins, leaving the cylinder loose. #line:tut5_craft_hi
<<endpassive>>

<<antipassive Craft when craft <= 1>>
Craft: It's a heavy iron padlock. You wouldn't know which end of a pick to hold. #line:tut5_craft_lo
<<endantipassive>>

Keeper: Nobody goes up the tower without a pass or a very good reason. #line:tut5_intro
-> Pick the lantern-room lock <<white_check PickLock on craft prob 1/3 reopen_on_mods>>
    <<mod +1/3 "Oiled file" when has_file>>
    <<pass>>
        <<set has_key = true>>
        Narrator: The tumbler clicks free. You pocket the spare key inside the latch. #line:tut5_pick_pass
    <<fail>>
        Narrator: The pin jams. Grab better tools or study the lock diagram to try again. #line:tut5_pick_fail
    <<endcheck>>
-> Talk the keeper into handing over the key <<red_check PersuadeKeeper prob 1/4>>
    <<mod +1/4 "Sharp tongue" when persuasion >= 4>>
    <<mod +1/4 "Silver locket" when has_locket>>
    <<pass>>
        <<set has_key = true>>
        Keeper: Fine. Light it quick before the packet boat hits the shoals. #line:tut5_persuade_pass
    <<fail>>
        Keeper: Nice speech. Still no. Don't ask again. #line:tut5_persuade_fail
    <<endcheck>>
-> Hand over the silver locket as collateral <<if has_locket>>
    <<set has_key = true>>
    Keeper: Fair enough. I'll hold this till the lamp burns bright. #line:tut5_fallback
-> Back away
    Narrator: You step back from the gatehouse door. #line:tut5_leave
===
```

Here's how each skill mechanic works:

- **`<<white_check PickLock on craft prob 1/3 reopen_on_mods>>`:** A retryable check. If the roll fails, `PickLock` locks until either `craft` increases (for instance via `StudyLockDiagram` in the boathouse) or a modifier changes (`reopen_on_mods`, like finding the oiled file).
- **`<<red_check PersuadeKeeper prob 1/4>>`:** A one-shot check. Once attempted, it locks forever. Modifiers (`<<mod +1/4 ... when ...>>`) stack onto the base probability whenever their condition holds.
- **`<<passive>>` and `<<antipassive>>`:** Read-only inner-voice interjections that fire automatically when a stat is high or low. They cost zero extra states during verification because they never mutate world variables.
- **Fallback branch:** Handing over the silver locket guarantees a deterministic backup even if every dice roll fails.

---

## Checking Odds and Softlocks

At the bottom of [`05_skill_checks.jaq`](../../examples/tutorial/05_skill_checks.jaq), we add a probability requirement alongside `no_softlock`:

```text
reachable CanLightBeacon: EF beacon_lit;
no_softlock AlwaysWinnable: AG (!beacon_lit => EF beacon_lit);
prob_max HighWinOdds: beacon_lit >= 1/2;
```

Run `jaquay check` and `jaquay stats`:

```bash
cargo run --offline --bin jaquay -- check examples/tutorial/05_skill_checks.jaq
cargo run --offline --bin jaquay -- stats examples/tutorial/05_skill_checks.jaq --target 'beacon_lit'
```

`jaquay check` verifies all 1,504 reachable states across both builds:

```text
[PASS] AlwaysWinnable         (no_softlock) — verified across all 1504 reachable states
[PASS] HighWinOdds            (prob_max) — prob_max = [1.000000, 1.000000] (>= 1/2 = 0.500000) — verified sound lower bound
```

And `jaquay stats` prints exact probability bounds for reaching `beacon_lit`:

```text
=== JaquayScript Exact Probabilistic & Branch-Mass Audit: examples/tutorial/05_skill_checks.jaq ===
States: 1504 | MDP player choices: 2854 | Policy: uniform | Truncated: false | eps: 1e-9

Target `beacon_lit`:
  Policy (uniform) P = 1.000000 ([1.000000, 1.000000]) | MDP P_min = [0.000000, 0.000000] | MDP P_max = [1.000000, 1.000000]
```

`MDP P_max = [1.000000, 1.000000]` means a player who plays to win can guarantee lighting the beacon 100% of the time (even if both dice rolls fail, because the locket collateral fallback exists). `MDP P_min = 0` simply reflects that a player can choose to walk back and forth between the pier and boathouse forever without ever lighting the beacon.

---

## Auditing Character Builds (`jaquay builds`)

Run `jaquay builds` to verify what each starting archetype can actually experience:

```bash
cargo run --offline --bin jaquay -- builds examples/tutorial/05_skill_checks.jaq
```

```text
=== JaquayScript Build-Coverage & Skill-Chain Audit: examples/tutorial/05_skill_checks.jaq ===
Backend: explicit | Builds: 2 | Truncated: false

Build 'Diplomat' (init_states=1, reachable_states=752):
  Passives reached (1): Craft
  Anti-passives reached (1): Craft
  Endings: reachable:CanLightBeacon=OK
  Chain [SAT] auto:Craft: chain 'auto:Craft' is satisfiable in build 'Diplomat' (9 step(s))
    witness: Move(Pier->Gatehouse) -> Talk(GatehouseDoor) -> Choose(GatehouseDoor: "Back away") -> Move(Gatehouse->Pier) -> Move(Pier->Boathouse) -> StudyLockDiagram -> Move(Boathouse->Pier) -> Move(Pier->Gatehouse) -> Talk(GatehouseDoor)

Build 'Tinkerer' (init_states=1, reachable_states=752):
  Passives reached (1): Craft
  Anti-passives reached (0): (none)
  Endings: reachable:CanLightBeacon=OK
  Chain [UNSAT] auto:Craft: stage 1 ('antipassive(Craft)') is never reachable in build 'Tinkerer'
```

Look at what that caught and proved:

- Both `Diplomat` and `Tinkerer` can light the beacon (`reachable:CanLightBeacon=OK`).
- `Diplomat` starts clumsy (`craft = 1`), hears the low-skill `antipassive` line at the door, can study the lock diagram in the boathouse (`+3` craft), and return to hear the high-skill `passive` line (`Chain [SAT] auto:Craft` in 9 steps).
- `Tinkerer` starts at `craft = 4`, so it immediately hears the high-skill line and never triggers the clumsy line (`Chain [UNSAT]`).

Next, we'll add living characters who can die or travel with you, a rising tide clock, and a storm phase that closes off part of the map.

Continue to [Chapter 6: Casts, Clocks, and World Phases](06-casts-clocks-and-phases.md).
