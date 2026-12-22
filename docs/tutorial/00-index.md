# JaquayScript Tutorial: The Saltmarsh Lighthouse

This tutorial walks through JaquayScript from scratch. You don't need to know Yarn Spinner, Ink, TLA+, or formal methods before you start. If you've ever written a game quest, a branching story, or basic `if` statements in any scripting language, you have everything you need.

Across the chapters, we'll build a small coastal adventure called **The Saltmarsh Lighthouse**. You start on a foggy pier, barter with a harbor keeper, weigh a smuggling dispute, roll dice on risky dialogue checks, track a night tide clock, and compile the finished world into Rust code your game can run.

Every `.jaq` file in this tutorial lives in [`examples/tutorial/`](../../examples/tutorial) and is verified automatically by the repo's test script.

---

## Setup (One Command)

Make sure you have Rust (`cargo`) installed, then build the `jaquay` CLI once from the repository root:

```bash
cargo build --offline --bin jaquay
```

You can now run commands with `cargo run --offline --bin jaquay -- <command>` (or run the compiled binary directly from `target/debug/jaquay`). Every command in this tutorial uses the `cargo run` form so you can copy and paste it straight into your terminal.

---

## Five Words Worth Knowing Up Front

JaquayScript borrows a few terms from interactive fiction and software checking. Here's what they mean in plain English:

- **State:** A snapshot of the entire game at one moment (where the player stands, how many coins they hold, which doors are unlocked, and which story flags are set).
- **Softlock:** A state where the player is still alive and can keep clicking around, yet can no longer finish the quest because they spent the wrong item or closed off the last path.
- **Invariant:** A rule that must stay true in every reachable state of the game (for example, "you can never stand inside the lantern room without holding the key").
- **Witness:** A move-by-move playthrough the checker prints to prove something good is possible (like reaching the ending in 4 moves).
- **Counterexample:** A move-by-move playthrough the checker prints to prove a bug can happen. Every counterexample is replayed through the actual runtime engine so you can trust it.

---

## Chapter Map

### Part 1: Worlds, Softlocks, Dialogue, and Real Choices

| Chapter | What you'll build and check | Example files |
| :--- | :--- | :--- |
| [1. Your First World](01-first-world.md) | Three rooms, a locked door, two actions, and your first safety + win checks. | [`01_first_world.jaq`](../../examples/tutorial/01_first_world.jaq) |
| [2. Catching Softlocks Before Players Do](02-catching-softlocks.md) | A classic shop softlock, how `no_softlock` catches it in 2 steps, and how to fix it cleanly. | [`02_softlock_bug.jaq`](../../examples/tutorial/02_softlock_bug.jaq), [`02_softlock_fixed.jaq`](../../examples/tutorial/02_softlock_fixed.jaq) |
| [3. Writing Dialogue From Scratch](03-dialogue-from-scratch.md) | Nodes (`title:` / `---` / `===`), choices, `<<if>>`, `<<once>>`, `<<detour>>`, and catching dead branches. | [`03_dialogue.jaq`](../../examples/tutorial/03_dialogue.jaq), [`03_dead_branch_bug.jaq`](../../examples/tutorial/03_dead_branch_bug.jaq) |
| [4. Making Choices Matter](04-meaningful-choices.md) | Multi-variable `<<match>>` tables, catching illusion-of-choice collapses, `jaquay matrix`, and `jaquay blindspots`. | [`04_illusion_bug.jaq`](../../examples/tutorial/04_illusion_bug.jaq), [`04_meaningful_choices.jaq`](../../examples/tutorial/04_meaningful_choices.jaq) |

### Part 2: Dice, Living Worlds, and Shipping

| Chapter | What you'll build and check | Example files |
| :--- | :--- | :--- |
| [5. Skill Checks, Dice, and Odds](05-skill-checks-and-odds.md) | One-shot red checks, retryable white checks, passive voice hooks, character builds, `jaquay stats`, and `jaquay builds`. | [`05_skill_checks.jaq`](../../examples/tutorial/05_skill_checks.jaq) |
| [6. Casts, Clocks, and World Phases](06-casts-clocks-and-phases.md) | Companions, killable NPCs (`failsafe_completable`), tide clocks (`rest_safe`, `deadline_feasible`), intentional lockouts (`missable_after`), and `jaquay runs`. | [`06_living_world_bug.jaq`](../../examples/tutorial/06_living_world_bug.jaq), [`06_living_world.jaq`](../../examples/tutorial/06_living_world.jaq) |
| [7. Growing a Real Project & Embedding It](07-scaling-and-embedding.md) | Multi-file `include`, state `slice`, interactive `jaquay sim`, localization CSVs (`jaquay strings`), and Rust `jaquay codegen`. | [`07_multi_file.jaq`](../../examples/tutorial/07_multi_file.jaq), [`07_harbor_cast.jaq.inc`](../../examples/tutorial/07_harbor_cast.jaq.inc) |

Start with [Chapter 1: Your First World](01-first-world.md).
