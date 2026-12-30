# At least nine live dice in a least-support seven-player counterexample

Assume that the optimized triangle plus two pairs fails to attain the seven-player value. Choose an optimal monotone Boolean strategy with the fewest live dice. A die is live if its bias lies strictly between zero and one.

[NineCore.branch](NineCore.lean) leaves two possibilities.

* A single isolated live pair can be set aside. The remaining five players have eight to ten live internal dice, and the original value is attainable by the five survivors and one independent pair.
* There are at least ten live dice, all degrees are at least two, and no pair passes the [signed deletion test](../signed-pairs/) at the full set.

In particular there are at least nine live dice. With exactly nine there must be a separate pair, and the five-player graph is $K_5$ with two edges removed. [NineCore.equality](NineCore.lean) distinguishes the two removed edges meeting at one vertex from the two being disjoint. The remaining eight-edge graphs on five vertices are still open here.

## Scope and proof

This is a support bound for a **least-support optimizer conditional on a strict improvement**. It uses neither a classification of seven-vertex eight-edge graphs nor an assertion that every seven-player table has this support. The proof combines [the degree bounds](../seven/src/CoreCases.lean), [the isolated-pair test](../seven/src/StrictPass.lean), and [the five-player eight-edge lower bound](https://github.com/Magicalliuning/math-research-supplements/blob/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice/SevenEdge5.lean). The two endpoints of an isolated pair have no other live input. Removing them decreases the number of live dice by exactly one.

[Residual.seven_nine_iff](NineWitness.lean) is a two-way reduction for the [original measurable game](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean) with private randomization. Any strict improvement yields a finite witness satisfying the branch test and the earlier restrictions. Conversely the witness itself specifies a measurable strategy beating the benchmark. The exact value remains open.

## Replay

Use Lean 4.33.1 and a built Mathlib v4.33.1 on Linux. Check out the [shared-dice supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice) at the linked commit. From the Mathlib checkout run

```bash
lake env bash /absolute/path/to/nine-core/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

The [source list](sources.tsv) pins the complete build through [SHA256SUMS](SHA256SUMS). The author checked dependency sources, rebuilt the three new modules in a fresh directory with compiled dependencies, and performed [ten axiom checks](verification.txt). [CheckNine](CheckNine.lean) includes type checks for the exact seven-player goal.

Liuning Peng with OpenAI Codex assistance in derivation, formalization and checking. The supplement builds on earlier work with Antigravity assistance. See [original credits](../README.md).
