# JaquayScript Language Reference

This guide covers `.jaq` file syntax and semantics. If you're brand new to JaquayScript, start with the [Beginner Tutorial](tutorial/00-index.md) instead (or read the front-door example in [README.md](../README.md)).

## 1. File Structure & Multi-File Composition

A `.jaq` file mixes top-level declarations (regions, enums, state variables, navmap edges, actions, actors, clocks, phases, properties) with Yarn-style dialogue nodes (`title: ... --- ... ===`). Comments use `//` for single lines.

Split large worlds across files with relative `include` paths:

```text
include "shared/cast.jaq.inc";
include "shared/predicates.jaq.inc";
```

Includes are deduplicated on diamond imports and reject cycles or absolute paths at parse time. Include fragments conventionally use `.jaq.inc` so whole-project scripts know which files are standalone entrypoints.

---

## 2. Types, Constants, Tags & State

Every state variable has a finite, bounded type so the model checker can verify it exhaustively.

| Type | Example | Notes |
| :--- | :--- | :--- |
| `bool` | `flag: bool = false;` | Standard boolean. |
| `int[lo..hi]` | `coins: int[0..100] = 5;` | Bounded integer; out-of-range arithmetic fails closed as a contract violation. |
| `enum` | `enum Mood { Calm, Tense }` | Finite named variants. |
| `symmetric enum` | `symmetric enum Slot { S1, S2, S3 }` | Interchangeable IDs enabling exact orbit reduction during search. |
| `region` | `loc: region = Pier;` | References a declared `region` name. |
| `set<E>` / `set<Region>` | `inv: set<Item> = { Torch };` | Finite bitset (`<= 256` elements). |
| `map<Enum, T>` | `rep: map<Faction, int[-5..5]> = { _: 0 };` | Total map packed into `<= 64` bits. |
| `record` | `record Stats { hp: int[0..10], mp: int[0..5] }` | Scalarized into backing state variables automatically. |
| `list<T, N>` | `log: list<Item, 4> = [];` | Bounded ordered list (`1 <= N <= 16`). |

### State & Nondeterministic Initializers

```text
const MAX_COINS = 20;
enum Item { Key, Torch }
region Pier, Gatehouse;

state {
    loc: region = Pier;
    coins: int[0..MAX_COINS] = 5;
    inv: set<Item> = { Torch };
    // Explore all listed starting values as distinct initial states:
    difficulty: int[1..3] = one_of { 1, 2, 3 };
}
```

### Pure Helpers & Named Tags

- `pure def name(x: int) -> bool { ... }` defines a pure compile-time-inlined expression helper.
- `tag ArmedAndReady = (Key in inv) && coins >= 5;` names a reusable boolean state predicate. Tags work inside guards, dialogue `<<if>>` checks, `jaquay tags`, and generated Rust `StateSnapshot::is_*()` methods.

---

## 3. Expressions & Operators

Operator precedence (lowest to highest, all binary operators left-associative):

1. `<=>` (iff)
2. `=>` (implies)
3. `||` (logical or)
4. `^` (logical xor)
5. `&&` (logical and)
6. `==`, `!=`, `<=`, `<`, `>=`, `>`, `in`, `!in`, `subset`
7. `union`, `intersect`, `diff`
8. `+`, `-`, `+|`, `-|` (`+|` and `-|` clamp to bounds; `+` and `-` check bounds and report overflow)
9. `*`, `/`, `%` (checked bounded; division by zero reports a runtime violation)
10. Unary `!`, `-` and postfix `.field`, `[index]`, `with` (`m with [k := v]`, `rec with { f: v }`)

Useful built-ins:

- Math: `min(a, b)`, `max(a, b)`, `clamp(x, lo, hi)`
- Sets & lists: `card(s)`, `is_empty(s)`, `len(xs)`, `head(xs)`, `tail(xs)`, `append(xs, v)`, `slice(xs, lo, hi)`, `contains(xs, v)`
- Local binding & branching: `let x = expr in body`, `if cond then a else b`
- Quantifiers & aggregations: `forall x in E :: P`, `exists x in E :: P`, `count x in E :: P`, `filter(s, x => P)`, `sum(D, x => expr)`, `fold(D, init, (acc, x) => expr)`, `choose_one(D, x => pred, default)`
- Spatial predicates: `at(R)`, `adjacent(R1, R2)`, `reachable(R1, R2)`, `can_reach(R)`
- Dialogue predicates: `visited(Node)`, `visit_count(Node)`, `in_dialogue`, `at_node(Node)`, `enabled(Action)`
- Inline multi-variable `match`: `match (mood, faction) { (Tense, Guild) => 1, _ => 0 }`

---

## 4. Spatial Maps (`navmap`)

Declare named regions and the edges between them. Edges can be two-way (`<->`) or one-way (`->`) and may carry a boolean `when` guard:

```text
region Pier, Gatehouse, LanternRoom;

navmap {
    edge Pier <-> Gatehouse;
    edge Gatehouse <-> LanternRoom when Key in inv;
    edge LanternRoom -> Pier; // one-way chute back down
}
```

Whenever the player isn't inside a dialogue, `Move(A -> B)` is automatically enabled for every open edge out of the player's current `region` variable.

---

## 5. Actions & Host Actions

Actions model world interactions outside dialogue. Every action must declare every state variable it can write in `modifies` (Hard-Core Invariant `I3`):

```text
action UnlockDoor() {
    requires at(Gatehouse) && (Key in inv) else "You need the lantern key.";
    modifies door_open;
    door_open = true;
    ensures door_open && old(coins) == coins;
}
```

Inside action bodies you can use:
- Assignments: `=`, `+=`, `-=`, `+|=` (saturating add), `-|=` (saturating sub), `m[k] = v`
- Control flow: `if cond { ... } else { ... }`, `assert cond;`, `assume cond;`
- Nondeterminism & weights: `nondet { branch A [weight 2] { ... } branch B { ... } }`
- Choosing & sampling: `choose x in Enum where P(x) { ... } else { ... }`, `sample x from pool_set { ... } else { ... }` (removes `x` from `pool_set` without replacement)
- External gameplay calls: `host action FightGuard() outcomes { Win, Lose } { ... match outcome { Win => { ... } Lose => { ... } } }`
- Host events: `emit EventName(arg1, arg2);`
- Postconditions: `ensures expr;` can reference `old(v)` (pre-step value) and `v'` (post-step value).

---

## 6. Yarn-Style Dialogue Nodes

Dialogue nodes live in the same `.jaq` file using `title:` headers, `---` body start, and `===` end:

```text
title: KeeperIntro
location: Gatehouse
requires: !beacon_lit
modifies: coins, has_key
---
Keeper: Looking for the lantern room? #line:kp_01
-> Buy the key (5 coins) <<if coins >= 5 && !has_key>> <<once>>
    <<set coins -= 5>>
    <<set has_key = true>>
    <<emit KeyPurchased(coins)>>
    Keeper: Don't drop it in the surf. #line:kp_02
-> Ask about the storm
    <<detour StormLore>>
-> Leave
    Keeper: Watch your step. #line:kp_03
===
```

Key dialogue headers and commands:
- **Headers:** `title:` (or `ambient title:` for zero-state-cost read-only banter), `location:`, `requires:`, `modifies:`, `ensures:`, `decreases:` (well-founded integer measure for cyclic dialogue loops).
- **Flow commands:** `-> Choice text <<if cond>> <<once>>`, `<<if cond>> ... <<elseif cond>> ... <<else>> ... <<endif>>`, `<<jump Node>>`, `<<detour Node>>` / `<<return>>` (stack depth up to `4`), `<<stop>>`.
- **State & host hooks:** `<<set var = expr>>`, `<<do Action()>>`, `<<emit Event(args...)>>`, `<<assert expr>>`, `<<assume expr>>`.
- **Multi-variable reaction tables:** `<<match (v1, v2) [exhaustive_reachable]>> <<case (A, B)>> ... <<default>> ... <<endmatch>>`. The checker flags dead arms and lets `jaquay blindspots` measure wildcard absorption.

---

## 7. Inline Skill Checks & Voice Hooks

Model dice/skill checks directly inside dialogue:

- **One-shot red check:** `<<red_check Persuade prob 1/2>> ... <<pass>> ... <<fail>> ... <<endcheck>>` locks permanently after one attempt.
- **Retryable white check:** `<<white_check Lockpick on skill prob 1/3>>` locks at the current `skill` watermark on failure and reopens when `skill` rises (or when a declared `<<reopen_on expr>>` condition changes).
- **Modifiers & probability rules:** `<<mod +1 when has_tool "Tools">>`, `<<prob_when cond => 3/4>>`.
- **Zero-state-cost passive voices:** `<<passive Logic when logic >= 4>> ... <<endpassive>>` and `<<antipassive Logic when logic < 2>> ... <<endpassive>>` fire read-only interjections without expanding the state space and are audited by `jaquay builds`.

---

## 8. Actors, World Phases, Clocks, Builds & Chains

- **Actors (`actor`):** Declare mortal/companion casts (`actor Scout { companion: true; location: Pier; disposition: int[-5..5] = 0; }`). Inject reactive party lines via `<<interject Scout when ...>>` or reusable slots (`<<interject_slot GateSlot>>`). Verify survivability with `failsafe_completable`.
- **World phases (`phase`):** Declare ordered narrative acts or threat tiers (`phase act { Dawn, Dusk, Night }` or threshold-driven bands) and guard intentional lockouts with `missable_after`.
- **Clocks (`clock`):** Model discrete day/slot/fatigue clocks (`tick(c)`, `rest(c)`) and check them with `rest_safe`, `deadline_feasible`, `co_reachable`, and `mutually_exclusive`.
- **Builds & skill chains (`build`, `chain`):** Define character archetypes (`build Detective { ... }`) and multi-stage narrative chains audited across builds by `jaquay builds`.

---

## 9. Properties, Slicing & Zones

```text
invariant NonNegativeCoins: coins >= 0;
transition_invariant KeyNeverLost: old(has_key) => has_key';
deadlock_free unless beacon_lit;
reachable CanWin: EF beacon_lit;
no_softlock AlwaysWinnable: AG (!beacon_lit => EF beacon_lit);
ctl CanReturn: AG (at(LanternRoom) => EF at(Pier));
temporal EventuallyWins: weak_fair(LightBeacon) => always (at(LanternRoom) => eventually beacon_lit);
meaningful_choice FactionMatters: faction == Smugglers vs faction == CoastGuard at ending != None strictly_differ_on (ending);
```

- **Compositional slicing:** `slice CoreLoop { abstract cosmetic_mood, rumor_count; }` over-approximates abstracted variables so safety proofs stay sound without enumerating cosmetic combinations (`jaquay check --all-slices`).
- **Assume-guarantee zones:** `zone Act1 { imports ...; exports ...; assumes_on_entry ...; exit_when ...; guarantees_on_exit ...; transitions_to Act2; }` checks multi-act worlds independently (`jaquay check-zones`).

See [docs/cli-and-audits.md](cli-and-audits.md) to run checks and audits, or [docs/spec.md](spec.md) for the formal invariant list.
