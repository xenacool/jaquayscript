# Host Integration & Tooling Guide

JaquayScript compiles your `.jaq` script into a typed Rust module backed by [`jaquay-runtime`](../crates/jaquay-runtime). Your game runs the exact same compiled IR and verified scalar kernel that `jaquay check` verified, eliminating drift between narrative specs and shipping code.

## 1. Generating Typed Rust Host Code

Run `jaquay codegen` to emit a self-contained Rust module for your `.jaq` file:

```bash
cargo run --offline --bin jaquay -- codegen examples/mini_jaquays/dungeon.jaq --out src/generated_dungeon.rs
```

The generated module embeds the canonical IR JSON (with machine-specific file paths stripped so fingerprints match across machines) and exports:

- **`Region`**, user **`enum`** types, **`DialogueNodeId`**, **`WorldAction`**, and **`GameEvent`** enums.
- **`StateSnapshot`**: typed read-only view of every state variable plus `is_<tag>()` helpers for declared `tag` predicates.
- **`GameRuntime`**: wraps `CompiledProgram` and `WorldState` with typed `move_to`, `perform`, `perform_sampled`, `talk`, `available_choices`, `choose`, `choose_with_outcomes`, `save_json`, and `load_json`.
- **`GameHost` trait**: exhaustive callback hooks for every declared `<<emit Event(...)>>` so the Rust compiler flags unhandled events when writers add one.
- **`NavMapEngine` trait**: bridges your engine's live navmesh or tilemap to `verify_navmap_contract` and `verify_navmap_all_reachable`.

See [`examples/mini_jaquays/generated_dungeon.rs`](../examples/mini_jaquays/generated_dungeon.rs) and [`crates/jaquay-demo`](../crates/jaquay-demo) for working end-to-end examples.

---

## 2. Stepping Actions, Movement & Dialogue

```rust
let mut rt = GameRuntime::new();

// Walk along an open navmap edge
let step = rt.move_to(Region::Gatehouse)?;
step.dispatch(&mut my_host); // invokes GameHost callbacks for emitted events

// Run a world action (or inspect why it's blocked for UI tooltips)
if let Some(reason) = rt.explain_blocked_action(WorldAction::UnlockDoor) {
    println!("Blocked: {reason}");
} else {
    let step = rt.perform(WorldAction::UnlockDoor)?;
    step.dispatch(&mut my_host);
}

// Enter dialogue and pick a choice
let step = rt.talk(DialogueNodeId::KeeperIntro)?;
for line in &step.lines {
    println!("{}: {}", line.speaker.as_deref().unwrap_or(""), line.text);
}
for (idx, label) in rt.available_choices() {
    println!("[{idx}] {label}");
}
let next = rt.choose(0)?;
```

For randomized `sample` actions, call `rt.perform_sampled(action, &mut rng_state)` with your deterministic PRNG state. For `host action` outcomes or inline skill checks, call `rt.choose_with_outcomes(choice_idx, &["Lockpick::Pass"])` to supply the live gameplay result.

---

## 3. Line-by-Line UI Presentation (`DialoguePresenter`)

Games rarely dump an entire dialogue turn onto the screen at once. [`jaquay_runtime::DialoguePresenter`](../crates/jaquay-runtime/src/presenter.rs) buffers spoken lines, events, and effects so your UI can step line-by-line (click-to-continue, typewriter skip, and skill-check badge rendering):

- `presenter.phase()` returns `PresenterPhase::World`, `PresenterPhase::ReadingLine`, or `PresenterPhase::AwaitingChoice`.
- `presenter.current_line()`, `presenter.advance_line()`, and `presenter.skip_lines()` drive the dialogue box.
- `presenter.drain_events()` and `presenter.drain_effects()` hand off queued `<<emit>>` payloads cleanly.
- `presenter.choices()` returns `ChoicePresentation` structs with lock state (`PresenterCheckKind`, `PresenterCheckStatus`), active modifiers (`ActiveCheckModifier`), and blocked hints (`BlockedHint`) ready for UI widgets.

---

## 4. Checksummed Save/Load (`SaveState` JSON)

`GameRuntime::save_json()` serializes the full `WorldState` (variables, visited nodes, once-bits, detour stack, visit counts, inline check locks) alongside a `program_fingerprint` and FNV-1a checksum.

On load, `GameRuntime::load_json(&json)` fails closed if:
- the JSON is truncated or tampered with (checksum mismatch),
- the `.jaq` program schema changed incompatibly (fingerprint mismatch),
- any variable falls outside its declared `int[lo..hi]` / enum / bitset range, or
- any declared `invariant` fails on the loaded state.

If you also want to reject hand-edited saves representing unreachable states, call `rt.load_json_reachable(&json, max_states)`. For intentional migrations in dev tools, `jaquay_runtime::reseal_save_json(&json)` recomputes the checksum after an authorized edit.

---

## 5. Verifying Your Live NavMesh Against the Spec

Implement `NavMapEngine` for your tilemap or navmesh query layer and run a test in your engine crate:

```rust
let coverage = verify_navmap_all_reachable(&my_engine)
    .expect("live engine navmesh drifted from .jaq navmap guards");
```

- `verify_navmap_all_reachable` checks every reachable `(vars, in_dialogue, spec adjacency)` configuration and reports exact bypasses (spec says closed, engine says walkable) or mismatches (spec says open, engine says blocked) with a replayed witness trace.
- `verify_navmap_gate_abstracted` projects onto only the variables read by `navmap` guards, letting you verify huge worlds quickly.
- `jaquay nav-diff world.jaq engine_navmap.json` compares a level-editor JSON export directly from the CLI.

---

## 6. Fuzzing External Game Systems (`HostStateOracle`)

When your game has systems outside `.jaq` (combat HP, card decks, physics timers, real-time economies), implement [`jaquay_checker::HostStateOracle`](../crates/jaquay-checker/src/prob/host_oracle.rs) and call `fuzz_program_with_oracle`:

- Interleaves `.jaq` steps and external `HostAction` steps bit-deterministically.
- Evaluates host-side `ALWAYS` invariants (`check_invariants`) and `SOMETIMES` reachability tags (`check_witnesses`).
- Optionally overrides transition chance weights (`chance_weight`) with live engine probabilities for `smc_program_with_oracle`.
- Shrinks any failing combined trace (`shrink_combined_trace`) and verifies it via `replay_combined_trace`.

---

## 7. Localization, Visual Profilers & Editor LSP

- **Localization tables:** Run `jaquay strings world.jaq --format csv --check-ids` to export deterministic translation tables and fail if any spoken line or choice is missing a stable `#line:id` tag.
- **Offline HTML graph profiler:** Run `jaquay graph world.jaq --format html --out report.html` (or add `--highlight-failure AlwaysWinnable`) to get a zero-CDN interactive report with a NavMap heatmap, Sankey flow, clickable matrix grid, blindspots panel, and counterexample scrubber.
- **Editor integration (LSP 3.17):** Point any LSP client at `jaquay lsp` over stdio for live parse/compile/verification diagnostics, hover summaries, go-to-definition across `include` files, document symbols, and completions.
