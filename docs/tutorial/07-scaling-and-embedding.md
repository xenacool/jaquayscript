# Chapter 7: Growing a Real Project & Embedding It

Once a story grows past a few rooms, you'll want to organize files cleanly, keep checks fast when cosmetic counters multiply, hand dialogue lines to translators, and wire the verified script into your game engine.

Let's walk through all four using [`examples/tutorial/07_multi_file.jaq`](../../examples/tutorial/07_multi_file.jaq) and [`examples/tutorial/07_harbor_cast.jaq.inc`](../../examples/tutorial/07_harbor_cast.jaq.inc).

---

## 1. Splitting Across Files with `include`

Put shared companions, enums, or named tags in a `.jaq.inc` fragment (using `.jaq.inc` signals that it's a shared module, so whole-project test scripts don't try to check it standalone):

```text
// examples/tutorial/07_harbor_cast.jaq.inc
actor Maren {
    home: Pier;
    status: Alive;
    disposition: int[-5..5] = 1;
    companion: true;
    in_party: true;
    killable: false;
}

tag BeaconReady = has_key && !beacon_lit;
```

Pull it into your main world file with a relative `include`:

```text
include "07_harbor_cast.jaq.inc";
```

Diamond imports are deduplicated automatically, and cyclic or absolute paths are rejected at parse time.

---

## 2. Slicing Away Cosmetic Variables (`slice`)

Suppose your game tracks cosmetic counters like `rumor_count: int[0..4] = 0;` that add flavor text without affecting whether the lantern door opens. In a large game, five cosmetic counters can multiply the state count by thousands.

Declare a `slice` block listing the cosmetic variables to abstract away:

```text
// Abstract cosmetic `rumor_count` so safety checks stay fast on large worlds.
slice CoreBeacon {
    abstract rumor_count;
}
```

Compare a full check against `--all-slices`:

```bash
cargo run --offline --bin jaquay -- check examples/tutorial/07_multi_file.jaq
cargo run --offline --bin jaquay -- check examples/tutorial/07_multi_file.jaq --all-slices
```

Full check walks `45` states. The `CoreBeacon` slice drops that `5x` to `9` states while soundly proving `LanternNeedsKey` and confirming the `CanLightBeacon` witness on the concrete program:

```text
=== JaquayScript Sound Slice Report 'CoreBeacon': examples/tutorial/07_multi_file.jaq ===
Abstracted vars (1): rumor_count
Retained vars (8): loc, coins, has_key, beacon_lit, Maren.status, Maren.loc, Maren.disposition, party
Projected state space: 9 states, 16 transitions (max_states: 100000, truncated: false)
...
[PASS] LanternNeedsKey        (invariant) — held across all 9 reachable states
[PASS] CanLightBeacon         (reachable) — witness found in 5 step(s) (state #6) (witness independently confirmed on full concrete program)
```

(When a world grows into multiple acts, you can also split it into independent `zone` files verified additively with `jaquay check-zones`; see [`examples/linked_acts/`](../../examples/linked_acts).)

---

## 3. Interactive Playtesting & Scripted Smoke Tests (`jaquay sim`)

Before writing a line of game UI, you can play through your `.jaq` file in the terminal (or run a scripted smoke test with `expect` assertions):

```bash
cargo run --offline --bin jaquay -- sim examples/tutorial/07_multi_file.jaq \
  --script "go Gatehouse; talk HarborKeeper; choose 0; expect event=KeyBought; go LanternRoom; do LightBeacon; expect beacon_lit=true; expect event=BeaconLit"
```

```text
> go Gatehouse
→ Move(Pier->Gatehouse)
  You are in Gatehouse. Open exits: Pier
> talk HarborKeeper
→ Talk(HarborKeeper)
  Keeper: Five coins for the brass key, same as always. #line:tut7_intro
  [0] Buy the lantern key (5 coins)
  [1] Leave
> choose 0
→ Choose(HarborKeeper: "Buy the lantern key (5 coins)")
  Keeper: Straight up the iron stairs. #line:tut7_bought
  Maren: Good, we've got it. Let's get the lamp burning. #line:tut7_maren
  ⚑ event: KeyBought(0)
  (dialogue ended)
> expect event=KeyBought
  ✓ event KeyBought was emitted
> go LanternRoom
→ Move(Gatehouse->LanternRoom)
  You are in LanternRoom. Open exits: Gatehouse
> do LightBeacon
→ LightBeacon
  ⚑ event: BeaconLit(0)
> expect beacon_lit=true
  ✓ beacon_lit = true
> expect event=BeaconLit
  ✓ event BeaconLit was emitted
Script completed: 8 command(s) OK
```

Drop `--script ...` to launch an interactive REPL (`look`, `go`, `talk`, `choose`, `do`, `undo`, `save`, `load`), or pass `--replay-failure <PropertyName>` to step through a failing counterexample interactively.

---

## 4. Exporting Localization Strings & Generating Rust Host Code

### Translator CSV (`jaquay strings`)

Every line tagged with `#line:...` exports straight to CSV or JSON for voice recording and localization:

```bash
cargo run --offline --bin jaquay -- strings examples/tutorial/07_multi_file.jaq
```

```csv
node,line_id,speaker,text,tags
HarborKeeper,tut7_intro,Keeper,"Five coins for the brass key, same as always.",
HarborKeeper,tut7_bought,Keeper,Straight up the iron stairs.,
HarborKeeper,tut7_maren,Maren,"Good, we've got it. Let's get the lamp burning.",
HarborKeeper,tut7_leave,Keeper,Suit yourself.,
```

Pass `--check-ids` in CI to fail if any dialogue line is missing a `#line:` ID or duplicates an existing one.

### Typed Rust Host Module (`jaquay codegen`)

When you're ready to wire the script into your Rust game, generate a strongly typed host module:

```bash
cargo run --offline --bin jaquay -- codegen examples/tutorial/07_multi_file.jaq --out src/lighthouse_world.rs
```

That emits a self-contained Rust module with:

- Typed enums (`Region`, `Action`, `HostEvent::KeyBought(i64)`, `HostEvent::BeaconLit(i64)`).
- A `StateSnapshot` struct with generated `is_beacon_ready()` tag helpers.
- A `GameWorld` engine backed by `jaquay-runtime` (`DialoguePresenter`, `save_state_json` / `load_state_json` checksummed saves, and the exact same compiled IR that `jaquay check` just verified).

---

## Where to Go Next

- **Embed it in your engine:** Read [docs/host-integration.md](../host-integration.md) for the full Rust integration pattern (`DialoguePresenter`, `NavMapEngine`, and `HostStateOracle` fuzzing).
- **Look up any syntax:** Keep [docs/language-reference.md](../language-reference.md) handy for sets, maps, records, lists, quantifiers, and temporal operators.
- **Browse every audit command:** See [docs/cli-and-audits.md](../cli-and-audits.md) for `economy`, `investigate`, `graph --format html`, `budget`, and `lsp`.
- **Inspect bigger examples:** Browse [`examples/`](../../examples) for multi-act linked zones, skill-check demos, and the playable ASCII demo (`cargo run --offline --release --bin jaquay-demo -- --seed 42`).
