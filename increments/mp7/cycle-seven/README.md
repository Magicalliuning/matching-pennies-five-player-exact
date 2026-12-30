# An edge count for every odd team size

Let $n=|S|+2k$ be odd and at least five. Start with any binary-dice table, including randomized rows. Count only nondegenerate dice with **both** endpoints in $S$. All other inputs of surviving players are still available. Write $E(S)$ for this set of live internal edges.

If the two unanimity probabilities on $S$, multiplied respectively by $a^k$ and $(1-a)^k$ for a common pair bias $a$, both exceed the optimized triangle-and-pairs benchmark, then [OddKernel.nine_excess](OddCount.lean) proves

$$2|E(S)|\ge |S|+9.$$

In the full team this is $|E|\ge (n-3)/2+6$. The theorem concerns the number of nondegenerate binary dice. For the continuous game the [measurable reduction](../terminal/) supplies a binary witness whenever the proposed optimum fails.

At equality [OddKernel.equality_set](OddCount.lean) finds a surviving subset with at least the starting payoff, after detaching further pairs. Exactly one internal edge is lost per additional pair. The resulting set has seven vertices and eight edges, or nine vertices of degree two.

## Argument

[OddKernel.prune](OddKernel.lean) repeatedly removes a leaf and its neighbor while keeping the other rows unchanged. A Hall violation is impossible above the benchmark. Once all degrees are at least two, the degree sum suffices from nine vertices onward. The [five-player bound](https://github.com/Magicalliuning/math-research-supplements/blob/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice/SevenEdge5.lean) excludes seven or fewer internal edges for five survivors.

For seven survivors, [EightSeven](EightSeven.lean) reduces a seven-edge exception to a cycle or a disjoint triangle and four-cycle. [EightCycle](EightCycle.lean) proves the cycle bound for **all** $k$. An ignored input is integrated at the opposite endpoint. An edge determining the winning colour permits deletion of both endpoints. In the essential case, neighboring AND and OR gates yield such an edge. For uniform AND or uniform OR the earlier seven-cycle product estimate suffices. [EightEmbedding](EightEmbedding.lean) transports the finite game without losing the two unanimity probabilities or changing the internal count.

This gives at least eight edges for any improving seven-player residual table. The [separate nine-edge result](../nine-core/) concerns a least-support optimizer of the actual seven-player game. The exact value is open.

## Reproduction

Use Lean 4.33.1, a built Mathlib v4.33.1 checkout on Linux, and the [pinned shared-dice supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice). Run from Mathlib

```bash
lake env bash /absolute/path/to/cycle-seven/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

The [manifest](sources.tsv) has 426 modules. We checked all dependency source hashes and recompiled the six new modules in a fresh directory on compiled dependencies, including [14 axiom checks](verification.txt) and [type checks](CheckThreshold.lean).

Liuning Peng with Antigravity and OpenAI Codex assistance in proof development and checking. See the [credits](../README.md). The seven-cycle calculations build on the [earlier unweighted case](https://github.com/Magicalliuning/math-research-supplements/blob/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice/SixEdge.lean).
