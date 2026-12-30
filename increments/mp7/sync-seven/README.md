# A simultaneous diagonal test at a seven-player optimum

[Sync.inevitable](SyncConflict.lean) gives a necessary condition on the two winning supports in every least-live-support optimal monotone binary table. It applies to any two different live dice $d,e$, whether or not they share an endpoint. Restrict both winning sets to configurations with $x_d=x_e$.

Assign every remaining die to any pair of the seven players, including repeated assignments. There must be a heads-winning configuration $x$, a tails-winning configuration $y$ and a player who sees exactly the same assigned bits on $x$ and $y$. Both configurations have positive probability at the original biases. The discarded coordinate is $e$.

## Reason

At a minimum-support maximizer the two columns are both the value $v$. For a suitable weight $w$ between zero and one, the [corner inequalities](../seven/src/Corners.lean) give weighted score strictly larger than $v$ at both simultaneous pins 00 and 11. The heads score straddles $v$. [SyncMix](SyncMix.lean) mixes these two pins so **both** scores strictly exceed $v$. The mixture uses a single replacement bit and leaves all other biases unchanged.

This coupled law is only a comparison. Different players cannot in general all observe the same random bit. If the two restricted supports admitted any assignment separating them at each player, [the reassignment proof](../rewiring/) would give a legal binary strategy dominating both comparison scores. That contradicts optimality. No check on the anti-diagonal 01 and 10 is needed for this test.

[SyncWitness](SyncWitness.lean) adds the test to the [ten-edge reduction](../ten-core/). The original measurable seven-player equality holds if and only if there is no resulting witness. This applies both with and without an isolated pair. The remaining support search and the exact value are open.

## Reproduction

Use a built Mathlib v4.33.1 checkout on Linux with Lean 4.33.1 and the [pinned shared-dice supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice). From Mathlib run

```bash
lake env bash /absolute/path/to/sync-seven/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

The [manifest](sources.tsv) lists 619 modules. We checked the dependency hashes and built four extensions on compiled dependencies in a fresh directory with [13 axiom reports](verification.txt) and [explicit type checks](CheckSync.lean).

Liuning Peng with OpenAI Codex assistance in mathematics, formalization and checking. Includes prior work with Antigravity assistance. See [credits](../README.md).
