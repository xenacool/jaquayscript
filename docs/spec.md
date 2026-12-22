# JaquayScript Language & Verification Specification (Hard Core)

JaquayScript compiles branching dialogue, world state, and spatial navigation into a single finite-state intermediate representation (`jaquay-ir`) backed by a verified scalar kernel (`jaquay-kernel/src/v1.rs`).

## Architecture Overview

1. **Dialogue authoring (`jaquay-lang`):** Yarn-style nodes (`---` / `===`), spoken lines, `#tags`, `#line:id`, multi-file `include "..."`, read-only `ambient` nodes, `->` choices, `<<if>>`, `<<set>>`, `<<jump>>`, `<<detour>>`, `<<return>>`, `<<stop>>`, `<<once>>`, `<<do>>`, parameterized `<<emit Event(args...)>>`, inline `<<check>>` / `<<red_check>>` / `<<white_check>>` skill checks, `<<passive>>` / `<<antipassive>>` hooks, and companion `<<interject>>` blocks.
2. **Model checking & design audits (`jaquay-checker`):** Explicit BFS, symbolic ROBBD, and quantitative MDP/DTMC analysis run over the joint product state space `(WorldState × NavMap × DialoguePC/Stack × CheckLocks)`.
   - Safety invariants (`invariant`, `transition_invariant`, `deadlock_free`).
   - Branching-time CTL, anti-softlock, and narrative checks (`EF`, `AG`, `AF`, `EG`, `E[P U Q]`, `A[P U Q]`, `no_softlock`, `meaningful_choice`, `reaction_coverage`, `failsafe_completable`, `missable_after`, `rest_safe`, `deadline_feasible`, `co_reachable`, `mutually_exclusive`).
   - Linear-time liveness under weak and strong fairness (`always`, `eventually`, `~>`, `until`, `weak_until`, `weak_fair`, `strong_fair`).
   - Compositional scaling (`symmetric enum` orbit reduction, `--por`, `--guided`, `--symbolic` ROBBD, over-approximate `slice`, assume-guarantee `zone`, and NuXmv `.smv` export).
   - Quantitative and design audits (`stats`, `blindspots`, `matrix`, `builds`, `runs`, `budget`, `economy`, `investigate`, `tags`).
3. **Host integration & tooling (`jaquay-runtime`, `jaquay-codegen`, `jaquay-cli`):** Typed Rust host bindings (`Region`, enums, `StateSnapshot`, `GameRuntime`), line-by-line `DialoguePresenter`, checksummed `SaveState` JSON, `NavMapEngine` contract checks, `jaquay nav-diff`, `jaquay strings`, `jaquay graph`, `jaquay sim`, and a zero-dependency `jaquay lsp` server.
4. **Formal backing (`proofs/`):** `crates/jaquay-kernel/src/v1.rs` is a zero-dependency `no_std` scalar kernel verified from captured MIR by official `google/anneal`. `proofs/metatheory` proves kernel algebra, CTL fixpoints, fair-lasso and deadlock-stem LTL refutations, assume-guarantee zones, symmetry orbit lifting, and executable `O(n + E)` certificate checkers (`jaquay-lean-oracle` / `jaquay verify-cert`). Slicing (`slice`) and partial-order reduction (`--por`) are empirically differential-tested in Rust. See [docs/tcb-and-verification.md](tcb-and-verification.md) for measured LoC, theorem counts, and caveats.

---

## Hard-Core System Invariants

- **I1 (Zero Model-Runtime Drift):** Model-checker transitions and generated host runtime transitions execute the exact same operational semantics over `jaquay-ir` + `jaquay-kernel`, tied together by `jaquay-runtime`, deterministic `program_fingerprint` hashing, and automated codegen parity tests.
- **I2 (Kernel Totality & UB-Freedom):** Every Profile v1 function in `jaquay-kernel/src/v1.rs` is total (zero panics, silent wraparound, or undefined behavior) for all inputs satisfying `Specs.safety`.
- **I3 (Strict Variable Frame Preservation):** Every declared `state` variable outside an action or dialogue node's `modifies` mask stays unchanged across every transition (`check_var_frame` checks `(pre ^ post) & !allowed_mask == 0` via Anneal-verified `v1::bitset256_frame_preserved`). Structural runtime fields (`region`, `visited_nodes`, `visit_counts`, `once_used`, `check_locks`, and `dialogue`) follow their dedicated operational rules outside `modifies`.
- **I4 (Bounded Dialogue Execution):** Dialogue micro-steps terminate per turn under a bounded step cap, static `detour` stack depth `<= 4`, and well-founded `decreases:` checks on cyclic dialogue loops.
- **I5 (Fail-Closed Soundness & Trace Replay):** Every counterexample and witness trace (explicit, symbolic ROBBD, sliced, symmetry-reduced, or build-chain) replays through the concrete transition semantics. Hitting `max_states` or `max_bdd_nodes` returns `BoundedUnknown` or an error, never `Pass`; unsupported symbolic LTL properties emit `UnsupportedInSymbolic`.
- **I6 (Explicit Receipts & Assumptions):** Every `assume` statement, state or BDD cap, skipped verification stage, `f64` vs. exact-rational boundary, and Anneal taint flag is printed explicitly in reports.

---

## Environmental Assumptions & Trust Boundaries

Every verdict holds under `(Spec && Assumptions) => Properties`:

1. **Parser & IR fidelity:** `jaquay-lang` and `jaquay-ir` lower `.jaq` source accurately into the finite transition system or MDP graph inspected by `jaquay-checker` and exported into certificates.
2. **NavMesh fidelity:** The game engine's walkable geometry matches the declared `navmap` edges in every reachable state (tested empirically via `verify_navmap_all_reachable(&dyn NavMapEngine)`).
3. **Host outcome & inline check fidelity:** External `host action` routines and inline skill checks terminate and return an outcome variant matching the real gameplay result without mutating modeled state outside `GameRuntime`.
4. **Atomic single-threaded steps:** Transitions on `GameRuntime` run atomically without concurrent or re-entrant mutation.
5. **Bounded domains & TCB separation:** Modeled state fits within `BitSet256` and kernel bounds (`<= 256` regions/vars/nodes/once-choices, `int[lo..hi]`, detour stack depth `<= 4`, `visit_count` saturating at `255`). See [docs/tcb-and-verification.md](tcb-and-verification.md) for the exact 3-tier TCB breakdown (Anneal `v1.rs`, Lean 4 metatheory + `jaquay-lean-oracle`, and the empirically tested Rust workspace).

---

## Operator & Construct Summary

- **Types:** `bool`, `int[lo..hi]`, `enum`, `symmetric enum`, `region`, `set<E>`, `set<Region>`, `map<E, T>`, scalarized `record`, bounded `list<T, N>`.
- **Declarations & composition:** `include "rel/path.jaq";`, `const`, `pure def`, `let ... in ...`, `one_of`, `tag`, `actor`, `phase`, `clock`, `build`, `chain`, `slice`, `zone`.
- **Boolean & comparison:** `!`, `&&`, `||`, `^`, `=>`, `<=>`, `==`, `!=`, `<`, `<=`, `>`, `>=`.
- **Arithmetic:** `+`, `-`, `*`, `/`, `%` (checked bounded); `+|`, `-|` (explicit saturating); `min`, `max`, `clamp`.
- **Sets, maps & lists:** `{A, B}`, `in`, `!in`, `subset`, `union`, `intersect`, `diff`, `card`, `is_empty`; `map<Enum, T>` (`{ A: v1, _: default }`, `m[k]`, `m with [k := v]`, `m[k] = v`); `list<T, N>` (`[a, b]`, `len`, `head`, `tail`, `append`, `slice`, `contains`).
- **Control & sampling:** `if c then a else b`, inline `match (v1, ...) [exhaustive_reachable]`, `choose x in Enum [where P(x)]`, `sample` without replacement, parameterized `action` / `host action`, `nondet` / `weighted`, `match outcome`.
- **Quantifiers & folds:** `forall x in D :: P`, `exists x in D :: P`, `count x in D :: P`, `filter`, `sum`, `fold`, `choose_one`.
- **Spatial / NavMap:** `edge A <-> B when P`, `edge A -> B when P`, `at(R)`, `adjacent(R1, R2)`, `reachable(R1, R2)`, `can_reach(R)`.
- **Dialogue & inline checks:** `ambient` read-only nodes, `visited(Node)`, `visit_count(Node)` (`0..=255` saturating), `in_dialogue`, `at_node(Node)`, `decreases:`, parameterized `<<emit Event(args...)>>`, `<<check>>`, `<<red_check>>`, `<<white_check ... on watermark>>` (`<<mod>>`, `<<prob_when>>`, `<<reopen_on>>`), `<<passive>>`, `<<antipassive>>`, `<<interject>>`.
- **Contracts:** `requires ... [else "hint"]`, `ensures`, `modifies`, `decreases`, `assert`, `assume`, `old(x)`, `x'`.
- **Properties & audits:** `invariant`, `transition_invariant`, `deadlock_free`, `reachable`, `no_softlock`, `ctl` (`AG`, `AF`, `EF`, `EG`, `E[P U Q]`, `A[P U Q]`), `temporal` (`always`, `eventually`, `~>`, `until`, `weak_until`, `weak_fair`, `strong_fair`), `meaningful_choice`, `reaction_coverage`, `prob_min`, `prob_max`, `choice_impact`, `failsafe_completable`, `missable_after`, `rest_safe`, `deadline_feasible`, `co_reachable`, `mutually_exclusive`, plus dead-node, dead-choice, and dead-arm checks.

See [docs/language-reference.md](language-reference.md) for full syntax examples and [docs/host-integration.md](host-integration.md) for Rust embedding APIs.
