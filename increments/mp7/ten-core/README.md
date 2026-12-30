# Excluding nine edges in a least-support seven-player counterexample

[TenCore.ten](TenCore.lean) rules out the entire nine-edge case of the [previous reduction](../nine-core/). Both ways of deleting two edges from a five-vertex clique are covered by the [same local projection proof](../eight-inputs/).

## Results

* **Five survivors.** [EightFive.five_sparse](EightFive.lean) bounds every binary table, including randomized rows, with at most eight nondegenerate internal dice on the five survivors. Any exterior inputs remain available. For any number $k$ of detached pairs and common bias $a$, the score $\min(a^k X,(1-a)^k Y)$ is at most the greatest triangle-and-pairs value with $k+1$ pairs. Neither an optimal table nor a minimum-support assumption is needed.
* **Every odd team size.** For any odd $n=|S|+2k\ge5$, [OddKernel.nine_floor](NineFloor.lean) proves that an improvement requires at least nine nondegenerate internal dice in $S$, as well as $2|E(S)|\ge |S|+9$. With exactly nine internal edges every remaining degree is at least two. The residual graph has five vertices with one missing edge, seven vertices, or nine vertices all of degree two.
* **Seven players.** If the proposed value is false, an optimum with the fewest live dice among monotone binary tables has at least **ten**. If there is a leaf, the graph consists of an isolated pair and either the five-vertex clique with one edge deleted or the whole five-vertex clique. Otherwise all degrees are at least two and every signed pair deletion fails. [TenWitness](TenWitness.lean) gives an equivalence with the existence of a strictly better measurable strategy, retaining the earlier network and payoff tests.
* **Measurable strategies.** [TenCore.measurable_ten](TenMeasure.lean) applies directly to every optimal measurable profile if the conjectured value fails at seven players. If the response probabilities depend pointwise only on the dice in a set $E$, then $|E|\ge10$. The set need not be an edge cover. The count includes a die read by just one endpoint.

These conclusions do not rule out all suboptimal seven-player profiles with nine live edges beating the benchmark. For any such binary profile, [seven_at_nine](EightFive.lean) still forces minimum degree two. The exact value is open.

## Proof links

[FiveLayout](FiveLayout.lean) chooses two missing edges and relabels the five players. [FiveBridge](FiveBridge.lean) uses the [cover-preserving binary reduction](https://github.com/Magicalliuning/math-research-supplements/blob/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice/SixEdgeBase.lean), then projects positive-mass wins onto the eight inputs. Monotonicity forces a directed difference at every vertex. The two support inequalities from [RouteBoth](../eight-inputs/RouteBoth.lean) now apply. In the uncovered measurable case we add a star for the purpose of the reduction. Removing its centre and an uncovered vertex leaves at most eight original edges on the remaining five players.

## Verification

From a built Mathlib v4.33.1 checkout, using Lean 4.33.1 on Linux and the [pinned shared-dice supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice), run

```bash
lake env bash /absolute/path/to/ten-core/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

The [manifest](sources.tsv) contains 618 modules. We checked dependency hashes and built the eight extension modules in an empty directory on compiled dependencies. See the [32 axiom queries](verification.txt) and [original-type checks](CheckTen.lean).

Liuning Peng with OpenAI Codex assistance in mathematics, formalization and checking. Based in part on earlier results developed with Antigravity assistance. See [credits](../README.md) and the [original problem](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean).
