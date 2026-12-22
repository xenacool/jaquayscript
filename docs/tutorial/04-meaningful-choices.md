# Chapter 4: Making Choices Matter

Every RPG fan knows the sting of the "illusion of choice." You spend an hour siding with the smugglers or the coast guard, reach the harbor council meeting, and hear the exact same speech either way.

Most bugs like that happen by accident. Two writers edit different branches, or a fallback `<<else>>` catches a combination nobody thought about. JaquayScript gives you three tools built specifically for this: `<<match>>` tables, `meaningful_choice` checks, and the `matrix` / `blindspots` audit commands.

---

## Catching an Illusion-of-Choice Bug

In this chapter, the player picks a faction (`Smugglers` or `CoastGuard`) on the pier, optionally grabs a stolen `HarborLog`, and attends `HarborCouncil` at the `DockOffice`.

Open [`examples/tutorial/04_illusion_bug.jaq`](../../examples/tutorial/04_illusion_bug.jaq):

```text
enum Faction { Undecided, Smugglers, CoastGuard }
enum Ending { None, SmugglerPort, PatrolPort, TownTruce, QuietHarbor }

region Pier, DockOffice;

state {
    loc: region = Pier;
    faction: Faction = Undecided;
    has_log: bool = false;
    ending: Ending = None;
}

navmap {
    edge Pier <-> DockOffice;
}

action SideWithSmugglers() {
    requires at(Pier) && faction == Undecided;
    modifies faction;
    faction = Smugglers;
}

action SideWithCoastGuard() {
    requires at(Pier) && faction == Undecided;
    modifies faction;
    faction = CoastGuard;
}

action GrabHarborLog() {
    requires at(Pier) && !has_log && ending == None;
    modifies has_log;
    has_log = true;
}

title: HarborCouncil
location: DockOffice
requires: faction != Undecided && ending == None
modifies: ending
---
Captain: The harbor vote is open. #line:tut4b_01
<<match (faction, has_log) exhaustive_reachable>>
    <<case (Smugglers, true)>>
        Captain: That ledger seals a compromise. #line:tut4b_02
        <<set ending = TownTruce>>
    <<case (CoastGuard, true)>>
        // BUG: both factions + HarborLog collapse into the exact same TownTruce ending!
        Captain: That ledger seals a compromise. #line:tut4b_03
        <<set ending = TownTruce>>
    <<case (Smugglers, false)>>
        Captain: The smugglers run the pier tonight. #line:tut4b_04
        <<set ending = SmugglerPort>>
    <<case (CoastGuard, false)>>
        Captain: Patrol boats lock down the bay. #line:tut4b_05
        <<set ending = PatrolPort>>
<<endmatch>>
===

meaningful_choice FactionMatters:
    faction == Smugglers vs faction == CoastGuard
    at ending != None
    strictly_differ_on (ending);
```

Two new features appear here:

1. **`<<match (faction, has_log) exhaustive_reachable>>`** branches on multiple variables at once without a tangle of nested `<<if>>` blocks. Adding `exhaustive_reachable` tells the checker: "fail if any reachable combination of `(faction, has_log)` has no matching `<<case>>`, and flag any `<<case>>` that can never happen."
2. **`meaningful_choice FactionMatters`** checks that two player branches (`faction == Smugglers` vs `faction == CoastGuard`) produce **strictly disjoint** values of `ending` whenever the player reaches the checkpoint `at ending != None`.

Run the checker:

```bash
cargo run --offline --bin jaquay -- check examples/tutorial/04_illusion_bug.jaq
```

```text
=== JaquayScript Verification Report: examples/tutorial/04_illusion_bug.jaq ===
State space: 20 reachable states, 31 transitions (max_states: 100000, truncated: false)
Assumptions: none (0 `assume` statements)

[FAIL] FactionMatters         (meaningful_choice) — illusion-of-choice overlap: both branches can converge with identical observables TownTruce
  Counterexample trace (kernel replay verified: true):
     0. <init>                           => loc=Pier, faction=Undecided, has_log=false, ending=None
     1. SideWithSmugglers                => loc=Pier, faction=Smugglers, has_log=false, ending=None
     2. GrabHarborLog                    => loc=Pier, faction=Smugglers, has_log=true, ending=None
     3. Move(Pier->DockOffice)           => loc=DockOffice, faction=Smugglers, has_log=true, ending=None
     4. Talk(HarborCouncil)              => loc=DockOffice, faction=Smugglers, has_log=true, ending=TownTruce
[INFO] Dialogue coverage: every dialogue node is reachable
[INFO] Action coverage: every action/branch is reachable
[INFO] Choice coverage: every dialogue choice is reachable
Convergence audits:
  [AUDIT] FactionMatters (meaningful_choice) — 3 distinct reachable outcome(s)

OVERALL VERDICT: [FAIL] One or more properties failed or exploration was bounded.
```

JaquayScript spotted the overlap immediately: if the player brings the harbor log, both `Smugglers` and `CoastGuard` collapse into `TownTruce`.

---

## Fixing the Finale

In [`examples/tutorial/04_meaningful_choices.jaq`](../../examples/tutorial/04_meaningful_choices.jaq), giving each faction its own ledger outcome (`SmugglerMonopoly` vs `PatrolCrackdown`) restores four genuinely distinct endings:

```text
enum Ending { None, SmugglerMonopoly, SmugglerPort, PatrolCrackdown, PatrolPort }
```

```text
<<match (faction, has_log) exhaustive_reachable>>
    <<case (Smugglers, true)>>
        Captain: With that ledger exposed, the smugglers take every dock. #line:tut4_02
        <<set ending = SmugglerMonopoly>>
    <<case (CoastGuard, true)>>
        Captain: With that ledger in hand, the patrol impounds every sloop. #line:tut4_03
        <<set ending = PatrolCrackdown>>
    <<case (Smugglers, false)>>
        Captain: The smugglers run the night tide. #line:tut4_04
        <<set ending = SmugglerPort>>
    <<case (CoastGuard, false)>>
        Captain: Patrol boats hold the channel. #line:tut4_05
        <<set ending = PatrolPort>>
<<endmatch>>
```

Run `jaquay check` on the fixed file:

```bash
cargo run --offline --bin jaquay -- check examples/tutorial/04_meaningful_choices.jaq
```

```text
[PASS] FactionMatters         (meaningful_choice) — strictly distinct convergence outcomes: branch A (2 outcome(s), e.g. SmugglerMonopoly) disjoint from branch B (2 outcome(s), e.g. PatrolCrackdown)
...
[PASS] AlwaysFinishes         (no_softlock) — verified across all 20 reachable states
...
Convergence audits:
  [AUDIT] FactionMatters (meaningful_choice) — 4 distinct reachable outcome(s)

OVERALL VERDICT: [PASS] All contracts, invariants, CTL/anti-softlock, and temporal properties verified.
```

---

## Auditing the Writers' Room with `matrix` and `blindspots`

When a scene reacts to three or four variables, writers often ask two practical questions: *"Which combinations can a player actually bring into this scene?"* and *"Are my `<<default>>` fallbacks quietly swallowing combinations I forgot to write?"*

### 1. List Every Reachable Combination (`jaquay matrix`)

```bash
cargo run --offline --bin jaquay -- matrix examples/tutorial/04_meaningful_choices.jaq --vars faction,has_log,ending --when 'ending != None'
```

```text
=== JaquayScript Reaction Matrix (explicit): examples/tutorial/04_meaningful_choices.jaq ===
Variables: (faction, has_log, ending)
Scope filter: ending != None
Reachable combinations: 4 / 30 static Cartesian (26 pruned unreachable, truncated: false)

    1. (CoastGuard, false, PatrolPort)  [3 step(s), replayed: true]  SideWithCoastGuard -> Move(Pier->DockOffice) -> Talk(HarborCouncil)
    2. (CoastGuard, true, PatrolCrackdown)  [4 step(s), replayed: true]  SideWithCoastGuard -> GrabHarborLog -> Move(Pier->DockOffice) -> Talk(HarborCouncil)
    3. (Smugglers, false, SmugglerPort)  [3 step(s), replayed: true]  SideWithSmugglers -> Move(Pier->DockOffice) -> Talk(HarborCouncil)
    4. (Smugglers, true, SmugglerMonopoly)  [4 step(s), replayed: true]  SideWithSmugglers -> GrabHarborLog -> Move(Pier->DockOffice) -> Talk(HarborCouncil)
```

Out of `30` naive combinations (`3 factions x 2 log states x 5 endings`), `26` are impossible and only `4` ever happen, with an exact playthrough printed for each one. Writers don't waste a week writing reactions for unreachable states.

### 2. Check Wildcard Pressure (`jaquay blindspots`)

```bash
cargo run --offline --bin jaquay -- blindspots examples/tutorial/04_meaningful_choices.jaq
```

```text
Reaction `match` wildcard pressure & wasted narrative entropy:
  dialogue node 'HarborCouncil' | hit=100.00% | specialized=4/4 tuples (0% wildcard) | H(S)=1.764 H(A)=1.764 wasted=0.000 bits
```

`specialized=4/4 tuples (0% wildcard)` and `wasted=0.000 bits` tell you every reachable combination gets its own dedicated arm instead of falling through into a generic `<<default>>`.

Next, we'll add dice rolls, character stats, and passive inner-voice hooks, and let JaquayScript compute exact win probabilities across starting character builds.

Continue to [Chapter 5: Skill Checks, Dice, and Odds](05-skill-checks-and-odds.md).
