# JaquayScript Examples Catalog

Every standalone `.jaq` file under `examples/` is checked automatically by `scripts/verify-local.sh`. Files with `bug` in their name are intentional failing specs that must fail closed (exit `1`) and emit a kernel-replayed counterexample trace; all other `.jaq` files must pass (exit `0`). Shared include fragments use the `.jaq.inc` suffix.

Run any example from the repository root with:

```bash
cargo run --offline --bin jaquay -- check <path/to/file.jaq>
```

---

## 1. Beginner Tutorial (`examples/tutorial/`)

Follow along chapter by chapter in [docs/tutorial/00-index.md](../docs/tutorial/00-index.md) (*The Saltmarsh Lighthouse*). Zero prior Yarn Spinner or formal-methods background required.

| File | Expected | What it demonstrates |
| :--- | :--- | :--- |
| [`01_first_world.jaq`](tutorial/01_first_world.jaq) | PASS | Regions, `navmap`, `state`, `action`, `invariant`, and `reachable` (`EF`). |
| [`02_softlock_bug.jaq`](tutorial/02_softlock_bug.jaq) | FAIL | Classic shop softlock caught in 2 steps by `no_softlock` (`AG`). |
| [`02_softlock_fixed.jaq`](tutorial/02_softlock_fixed.jaq) | PASS | Softlock fixed with cheaper spyglass + repeatable chore (`+|=`). |
| [`03_dialogue.jaq`](tutorial/03_dialogue.jaq) | PASS | Dialogue nodes (`title:` / `---` / `===`), choices, `<<if>>`, `<<once>>`, `<<detour>>`. |
| [`03_dead_branch_bug.jaq`](tutorial/03_dead_branch_bug.jaq) | FAIL | Impossible dialogue condition flagged as unreachable choice + softlock. |
| [`04_illusion_bug.jaq`](tutorial/04_illusion_bug.jaq) | FAIL | Illusion-of-choice collapse caught by `meaningful_choice`. |
| [`04_meaningful_choices.jaq`](tutorial/04_meaningful_choices.jaq) | PASS | Distinct `<<match>>` outcomes audited by `jaquay matrix` and `jaquay blindspots`. |
| [`05_skill_checks.jaq`](tutorial/05_skill_checks.jaq) | PASS | `<<white_check>>`, `<<red_check>>`, modifiers, `<<passive>>`/`<<antipassive>>`, `build`, `jaquay stats`, `jaquay builds`. |
| [`06_living_world_bug.jaq`](tutorial/06_living_world_bug.jaq) | FAIL | Killable questgiver single point of failure caught by `failsafe_completable`. |
| [`06_living_world.jaq`](tutorial/06_living_world.jaq) | PASS | Failsafe recovery, companion `<<interject>>`, `clock` (`rest_safe`, `deadline_feasible`), `phase` (`missable_after`), `jaquay runs`. |
| [`07_multi_file.jaq`](tutorial/07_multi_file.jaq) + [`07_harbor_cast.jaq.inc`](tutorial/07_harbor_cast.jaq.inc) | PASS | Multi-file `include`, `slice` (`--all-slices`), `jaquay sim`, `jaquay strings`, `jaquay codegen`. |

---

## 2. Standalone Mechanic Guides (`examples/guides/`)

Small, self-contained blueprints you can copy into your own project and inspect with specialized audit commands.

| File | Expected | Try this command |
| :--- | :--- | :--- |
| [`harbor_shop_economy.jaq`](guides/harbor_shop_economy.jaq) | PASS | `cargo run --offline --bin jaquay -- economy examples/guides/harbor_shop_economy.jaq --resources gold --targets BeaconLit` |
| [`harbor_shop_economy_bug.jaq`](guides/harbor_shop_economy_bug.jaq) | FAIL | `cargo run --offline --bin jaquay -- check examples/guides/harbor_shop_economy_bug.jaq` |
| [`clocktower_mystery.jaq`](guides/clocktower_mystery.jaq) | PASS | `cargo run --offline --bin jaquay -- investigate examples/guides/clocktower_mystery.jaq --clues clue_ledger,clue_mud,clue_watch --min-paths 2` |
| [`companion_camp.jaq`](guides/companion_camp.jaq) | PASS | `cargo run --offline --bin jaquay -- check examples/guides/companion_camp.jaq` |

---

## 3. Non-Linear Dungeons & Host Codegen

Complete playable worlds paired with generated Rust host modules (`generated_*.rs`).

| File | Expected | What it demonstrates |
| :--- | :--- | :--- |
| [`mini_jaquays/dungeon.jaq`](mini_jaquays/dungeon.jaq) | PASS | Classic looping dungeon with multiple routes and generated Rust host code ([`generated_dungeon.rs`](mini_jaquays/generated_dungeon.rs)). |
| [`mini_jaquays/dungeon_softlock_bug.jaq`](mini_jaquays/dungeon_softlock_bug.jaq) | FAIL | Softlock variant catching a permanently trapped dungeon state. |
| [`clockwork_tower/tower.jaq`](clockwork_tower/tower.jaq) | PASS | Multi-floor clockwork puzzle paired with [`generated_tower.rs`](clockwork_tower/generated_tower.rs). |
| [`clockwork_tower/tower_softlock_bug.jaq`](clockwork_tower/tower_softlock_bug.jaq) | FAIL | Gear-state softlock caught with a replayed counterexample. |
| [`sunken_reliquary/reliquary.jaq`](sunken_reliquary/reliquary.jaq) | PASS | Larger multi-room dungeon with generated host code ([`generated_reliquary.rs`](sunken_reliquary/generated_reliquary.rs)). |
| [`sunken_reliquary/reliquary_softlock_bug.jaq`](sunken_reliquary/reliquary_softlock_bug.jaq) | FAIL | Softlock variant on the reliquary puzzle. |

---

## 4. Multi-Act Linked Zones (`examples/linked_acts/`)

Verify a multi-act campaign additively by checking each act in isolation against its entry assumptions and exit guarantees:

```bash
cargo run --offline --bin jaquay -- check-zones \
  examples/linked_acts/act1_outskirts.jaq \
  examples/linked_acts/act2_catacombs.jaq \
  examples/linked_acts/act3_citadel.jaq
```

| File | Expected | Stage in campaign |
| :--- | :--- | :--- |
| [`act1_outskirts.jaq`](linked_acts/act1_outskirts.jaq) | PASS | Act 1 (`sample` without replacement); exports `has_pass` and `gold >= 1` into Act 2. |
| [`act2_catacombs.jaq`](linked_acts/act2_catacombs.jaq) | PASS | Act 2; assumes Act 1 exit guarantee and exports Act 3 entry state. |
| [`act3_citadel.jaq`](linked_acts/act3_citadel.jaq) | PASS | Act 3 finale; verifies end-to-end completion from Act 2's contract. |

---

## 5. Advanced CRPG Demos (`examples/showcase/`)

Full-featured worlds exercising JaquayScript's advanced narrative and probabilistic checks.

| File | Expected | Covered features |
| :--- | :--- | :--- |
| [`glass_parliament.jaq`](showcase/glass_parliament.jaq) + [`glass_parliament_bystanders.jaq.inc`](showcase/glass_parliament_bystanders.jaq.inc) | PASS | Multi-variable `<<match>>` convergence, `meaningful_choice`, `include`, `jaquay matrix`, `jaquay blindspots`. |
| [`glass_parliament_illusion_bug.jaq`](showcase/glass_parliament_illusion_bug.jaq) | FAIL | Illusion-of-choice convergence failure caught by `meaningful_choice`. |
| [`caverns_of_glass.jaq`](showcase/caverns_of_glass.jaq) | PASS | Three alternate dungeon routes, `decreases:` loop termination proof, `<<white_check>>`, `<<red_check>>`, and `--symbolic` ROBBD parity. |
| [`deck_of_fates.jaq`](showcase/deck_of_fates.jaq) | PASS | Exact sampling without replacement (`sample`), `card(deck)` conservation, and 20-arm `reaction_coverage` benchmark. |
| [`detective_checks_and_builds.jaq`](showcase/detective_checks_and_builds.jaq) | PASS | Dynamic check modifiers, `<<passive>>`/`<<antipassive>>` voices, `build` archetypes, and temporal skill `chain` checks (`jaquay builds`). |
| [`mortal_cast.jaq`](showcase/mortal_cast.jaq) | PASS | Killable NPCs, corpse-clue fallbacks, `failsafe_completable` (`max_kills all`), companion `<<interject_slot>>`, and `slice`. |
| [`blood_moon_chapel.jaq`](showcase/blood_moon_chapel.jaq) | PASS | Ordered `phase` progression, integer threshold bands, NavMap mutations, and `missable_after` contracts. |
| [`civic_election_clock.jaq`](showcase/civic_election_clock.jaq) | PASS | Cyclic time-of-day `clock`, midnight wrap-around `in_window`, `rest_safe`, and `deadline_feasible`. |

---

## 6. Classic Formal-Methods Benchmarks (`examples/benchmarks/`)

Standard state-space benchmarks verifying concurrency, symmetry reduction, and deadlock detection.

| File | Expected | Benchmark |
| :--- | :--- | :--- |
| [`water_jugs.jaq`](benchmarks/water_jugs.jaq) | PASS | Classic 3-gallon / 5-gallon water-jugs puzzle (`reachable` witness). |
| [`water_jugs_navmap.jaq`](benchmarks/water_jugs_navmap.jaq) | PASS | Water jugs reformulated with a spatial `navmap`. |
| [`dining_philosophers.jaq`](benchmarks/dining_philosophers.jaq) | PASS | Ordered-fork deadlock-free solution (`symmetric enum`, `deadlock_free`). |
| [`dining_philosophers_deadlock_bug.jaq`](benchmarks/dining_philosophers_deadlock_bug.jaq) | FAIL | Unordered fork pickup caught by `deadlock_free`. |
| [`leader_election.jaq`](benchmarks/leader_election.jaq) | PASS | Ring leader election with safety + liveness invariants. |
| [`leader_election_bug.jaq`](benchmarks/leader_election_bug.jaq) | FAIL | Broken election rule caught with a replayed counterexample. |
