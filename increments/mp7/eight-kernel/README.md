# Seven survivors need at least nine live internal edges

Let $n=7+2k$, fix any seven players $S$, and let $c$ be the greatest element of the triangle-and-pairs candidate set for $n$. Use independent binary dice on all pairs with arbitrary biases. Rows may be randomized. For a common bias $a$ for the detached pairs, write $X_S,Y_S$ for the two unanimity probabilities on $S$ with all their original inputs available.

[EightEdge7.seven_liveIn_ge_nine](EightResult.lean) proves that

$$\min(a^k X_S,(1-a)^k Y_S)>c \quad\Longrightarrow\quad |E(S)|\ge9,$$

where $E(S)$ counts nondegenerate dice with both endpoints in $S$. The proof also gives the Hall condition. It requires neither optimality nor minimal support. [OddKernel.sparse_seven](SevenLimit.lean) gives the full seven-player binary-table specialization for at most eight nondegenerate inputs.

For any odd $n\ge5$ the [earlier counting bound](../cycle-seven/) says that a strict improvement on a residual team must have $2|E(S)|\ge|S|+9$. At equality, [OddKernel.equality_nine_vertices](SevenLimit.lean) now reduces the witness to nine surviving players, each of internal degree two. It preserves or improves the payoff and loses exactly one internal edge per additional detached pair.

## Proof

* The seven-cycle result and the five-player seven-edge bound force at least eight edges. With exactly eight edges, a leaf would leave a five-player witness with at most seven edges. Connectivity and strict expansion for independent sets of size at least two then give [five possible graphs](EightClass.lean).
* [EightAssemble](EightAssemble.lean) transfers the problem to eight independent inputs, retaining the two column bounds. Inessential and decoding cases are handled separately. The remaining Boolean rows have degree two, three or four. [EightInclusion](EightInclusion.lean) reconciles the truth-table order with the lists used by the certificates.
* For each graph the finite tables reduce by symmetry and inclusion to certified pairs of winning sets. See [the first orbit calculation](EightOrbit1.lean) and [its application](EightGraph1.lean), with corresponding files for graphs 2 to 5. The five lists use 3, 3, 3, 2 and 2 certified bounds from the [pinned supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice).

This strengthens the [earlier nine-edge reduction](../nine-core/) on its support hypothesis. It covers the mathematical eight-edge case of [the proposed R3.H2 reduction](../r3-h2/). It does not resolve the nine-edge case or determine the exact value of the measurable game.

## Verification

Use Lean 4.33.1 and a built Mathlib v4.33.1 checkout on Linux, with the supplement at the commit linked above. From Mathlib run

```bash
lake env bash /absolute/path/to/eight-kernel/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

We checked the source hashes of the 428 dependencies and built the 26 extension modules in an empty directory on compiled dependencies. See the [454-module source manifest](sources.tsv), [63 axiom queries](verification.txt) and [type checks](CheckSevenLimit.lean).

Liuning Peng with Antigravity assistance on the original argument and certificate data, and OpenAI Codex assistance on proof reconstruction, additional reductions, formalization and checking. See [credits](../README.md).
