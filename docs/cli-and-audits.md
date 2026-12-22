# CLI Reference & Local Verification

Every `jaquay` command runs locally and offline. Pass `--json` on almost any subcommand for machine-readable output.

## Model Checking & Scaling

| Command | What it does |
| :--- | :--- |
| `jaquay check <file.jaq>` | Exhaustively checks all declared invariants, reachability goals, anti-softlock rules, CTL/LTL properties, dead dialogue nodes, and dead choices. Supports `--max-states`, `--por`, `--no-symmetry`, `--symbolic`, `--max-bdd-nodes`, `--slice <Name>`, `--all-slices`, `--audit-failsafes`, `--audit-phases`, `--audit-clocks`, `--guided`, `--fuzz-on-bounded <steps>`, and `--emit-cert <path.json>`. |
| `jaquay check-zones <z1.jaq> <z2.jaq> [...]` | Checks multi-act worlds zone-by-zone using assume-guarantee contracts without multiplying state spaces globally. Supports `--lint-diversity`, `--similarity-threshold <F>`, and `--strict`. |
| `jaquay fuzz <file.jaq>` | Runs bit-deterministic novelty-guided fuzzing (`--steps`, `--restarts`, `--seed`) with trace replay and shrinking. |
| `jaquay verify-cert <cert.json>` | Independently checks proof-carrying certificates emitted via `--emit-cert` using `--backend rust`, `--backend lean`, or `--backend both`. |

### Common Check Commands

```bash
# Standard explicit BFS check on a clean game and a buggy game
cargo run --offline --bin jaquay -- check examples/mini_jaquays/dungeon.jaq
cargo run --offline --bin jaquay -- check examples/mini_jaquays/dungeon_softlock_bug.jaq

# Symbolic ROBBD, partial-order reduction, slicing, and multi-zone checks
cargo run --offline --bin jaquay -- check examples/mini_jaquays/dungeon.jaq --symbolic
cargo run --offline --bin jaquay -- check examples/linked_acts/act1_outskirts.jaq --por
cargo run --offline --bin jaquay -- check-zones \
  examples/linked_acts/act1_outskirts.jaq \
  examples/linked_acts/act2_catacombs.jaq \
  examples/linked_acts/act3_citadel.jaq

# Classic formal-methods benchmarks
cargo run --offline --bin jaquay -- check examples/benchmarks/water_jugs.jaq
cargo run --offline --bin jaquay -- check examples/benchmarks/water_jugs_navmap.jaq --symbolic
cargo run --offline --bin jaquay -- check examples/benchmarks/dining_philosophers.jaq
cargo run --offline --bin jaquay -- check examples/benchmarks/leader_election.jaq

# Fuzzing fallback when an explicit search hits its state cap
cargo run --offline --bin jaquay -- fuzz examples/mini_jaquays/dungeon_softlock_bug.jaq --steps 2000 --seed 1
cargo run --offline --bin jaquay -- check examples/sunken_reliquary/reliquary_softlock_bug.jaq --max-states 200 --fuzz-on-bounded 2000

# Proof-carrying certificate emission and Lean 4 verification
cargo run --offline --bin jaquay -- check examples/mini_jaquays/dungeon.jaq --emit-cert /tmp/dungeon.cert.json
cargo run --offline --bin jaquay -- verify-cert /tmp/dungeon.cert.json --backend both
```

---

## Narrative & Systems Design Audits

| Command | What it audits |
| :--- | :--- |
| `jaquay matrix <file.jaq> --vars v1,v2,...` | Enumerates every reachable combination of selected variables (optional `--at-node`, `--when`, `--symbolic`) with a shortest replayed playtrace for each combination. |
| `jaquay stats <file.jaq>` | Computes exact/SIVI DTMC and MDP probabilities (`--policy uniform\|no-backtrack`, `--target`, `--coverage`, `--emit-cert`) or anytime-valid sequential Monte Carlo (`--smc`, `--smc-on-bounded`). |
| `jaquay blindspots <file.jaq>` | Finds unused active variables, wildcard-heavy reaction tables, wasted narrative entropy, rare state combinations, and write-only variables (`--strict-consequences`, `--emit-cert`). |
| `jaquay tags <file.jaq>` | Audits named `tag` predicates for reachability, dead tags, and cross-tag co-occurrence. |
| `jaquay builds <file.jaq>` | Checks per-build passive/anti-passive voice coverage, ending parity, and temporal skill-chain satisfiability (`--symbolic`, `--ending`). |
| `jaquay budget <file.jaq>` | Checks point-spread budgets, alignment axes, decay resets, and threshold slack (`--axes`, `--strict`). |
| `jaquay runs <file.jaq>` | Checks single-playthrough co-reachability and mutual exclusivity across target content (`--targets`). |
| `jaquay economy <file.jaq>` | Detects spend-softlocks, post-PONR supply traps, disposable key items, and arbitrage cycles (`--resources`, `--targets`, `--key-items`, `--loadouts`, `--strict`). |
| `jaquay investigate <file.jaq>` | Audits clue graphs for orphan clues, failure-forward paths, respawn loops, and Rule-of-Three redundant paths (`--min-paths`, `--clues`, `--respawn-var`). |

### Audit Examples

```bash
cargo run --offline --bin jaquay -- builds examples/showcase/detective_checks_and_builds.jaq --symbolic
cargo run --offline --bin jaquay -- check examples/showcase/blood_moon_chapel.jaq --symbolic
cargo run --offline --bin jaquay -- runs examples/showcase/civic_election_clock.jaq
cargo run --offline --bin jaquay -- economy examples/mini_jaquays/dungeon.jaq
cargo run --offline --bin jaquay -- investigate examples/showcase/detective_checks_and_builds.jaq
cargo run --offline --bin jaquay -- matrix examples/benchmarks/water_jugs_navmap.jaq --vars location,small,big --when "big == 4" --symbolic

# Probabilistic certificates verified by Lean 4
cargo run --offline --bin jaquay -- stats examples/showcase/deck_of_fates.jaq --emit-cert /tmp/fates_stats.cert.json
cargo run --offline --bin jaquay -- verify-cert /tmp/fates_stats.cert.json --backend lean
cargo run --offline --bin jaquay -- blindspots examples/showcase/deck_of_fates.jaq --emit-cert /tmp/fates_bs.cert.json
cargo run --offline --bin jaquay -- verify-cert /tmp/fates_bs.cert.json --backend lean
```

---

## Authoring, Export, Simulation & Host Tooling

| Command | What it does |
| :--- | :--- |
| `jaquay sim <file.jaq>` | Interactive or scripted playthrough simulator (`--script`, `--script-file`, `--replay-failure <PropertyName>`). |
| `jaquay graph <file.jaq> --format mermaid\|dot\|html\|svg` | Exports NavMap, dialogue, action, and counterexample graphs. `--format html` builds a self-contained offline profiler with counterexample scrubber, heatmap, Sankey flow, and clickable matrix. |
| `jaquay export <file.jaq> --format smv\|cubes\|ndjson` | Exports NuXmv `.smv` models, disjoint prime-implicant cubes, or reaction-quotient NDJSON records. |
| `jaquay codegen <file.jaq> [--out <path.rs>]` | Generates typed Rust host bindings (`Region`, enums, `StateSnapshot`, `GameRuntime`, `NavMapEngine` contract checks). |
| `jaquay navmap <file.jaq>` / `jaquay nav-diff <file.jaq> <nav.json>` | Exports NavMap JSON manifests, runs topology lints (`--lint-topology`, `--goal`), or diffs against an engine navmesh export. |
| `jaquay strings <file.jaq> --format csv\|json` | Exports deterministic Yarn localization string tables and checks `#line:id` coverage (`--check-ids`). |
| `jaquay lsp [--max-states <N>]` | Starts the zero-dependency LSP 3.17 stdio server (diagnostics, hover, go-to-definition, document symbols, completions). |

### Tooling Examples

```bash
# Play the 2D ASCII demo or verify its live tilemap against the .jaq spec
cargo run --offline --release --bin jaquay-demo -- --seed 42
cargo run --offline --release --bin jaquay-demo -- --verify-navmap
cargo run --offline --bin jaquay-demo -- --scenario mini --verify-navmap

# Replay a softlock counterexample step by step
cargo run --offline --bin jaquay -- sim examples/mini_jaquays/dungeon_softlock_bug.jaq --replay-failure AlwaysWinnable

# Export interactive HTML report, localization CSV, NavMap JSON, or generated Rust code
cargo run --offline --bin jaquay -- graph examples/mini_jaquays/dungeon_softlock_bug.jaq --format html --highlight-failure AlwaysWinnable --out /tmp/dungeon_bug.html
cargo run --offline --bin jaquay -- strings examples/mini_jaquays/dungeon.jaq --format csv --check-ids
cargo run --offline --bin jaquay -- navmap examples/clockwork_tower/tower.jaq --json
cargo run --offline --bin jaquay -- codegen examples/mini_jaquays/dungeon.jaq --out /tmp/dungeon_gen.rs
cargo run --offline --bin jaquay -- export examples/linked_acts/act1_outskirts.jaq --format smv --out /tmp/act1.smv
cargo run --offline --bin jaquay -- lsp
```

---

## Local Verification Script (`scripts/verify-local.sh`)

[`scripts/verify-local.sh`](../scripts/verify-local.sh) is the single local fail-closed verification entrypoint (replacing hosted CI and container builds):

| Stage | What it checks |
| :--- | :--- |
| `rust` | `cargo test --offline --workspace` across all 8 workspace crates (`371` tests) plus `cargo clippy -- -D warnings`. |
| `examples` | `jaquay check` on every `examples/**/*.jaq` (`*bug*.jaq` must fail with exit 1 and a counterexample; clean files must pass with exit 0). |
| `lean` | `lake -d proofs/metatheory build`, comment-aware scan rejecting `sorry`/`admit`/`axiom`/`native_decide`, and `#print axioms` audit over `138` theorems allowing only `propext`, `Quot.sound`, `Classical.choice`. |
| `lean-oracle` | Builds `jaquay-lean-oracle` and runs `JAQUAY_REQUIRE_LEAN_ORACLE=1` differential & mutation suites (`lean_reference_oracle`: `7/7`) plus proof-carrying certificate verification & `24` adversarial tamper probes (`certificate_checker`: `5/5`). |
| `anneal` | Official `google/anneal` (`cargo-anneal@0.2.0-alpha.18`) against `anneal-request.json` and `proofs/jaquay-kernel/requests/*.json` (`3/3` requests, `44/44` callable `v1.rs` functions). Checks Receipt v3 (`schema_version == 3`, `*_verified`, empty `taint_reasons`). Uses native `cargo anneal` on Linux or a native `aarch64-unknown-linux-gnu` Lima `vz` VM (`--containerd=none`, zero Rosetta) on macOS arm64. Loudly reports `SKIPPED` when unprovisioned. |

```bash
scripts/verify-local.sh                 # all stages; Anneal auto-detected (loudly SKIPPED if absent)
scripts/verify-local.sh --no-anneal     # run rust + examples + lean + lean-oracle only
scripts/verify-local.sh --only lean     # single stage: rust | examples | lean | lean-oracle | anneal
scripts/verify-local.sh --setup-anneal  # one-time native arm64-linux Lima vz setup + live Anneal verify
scripts/verify-local.sh --with-anneal   # require untainted Receipt v3 from Anneal for all requests
```
