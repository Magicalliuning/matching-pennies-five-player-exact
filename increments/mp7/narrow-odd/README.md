# Equality reduces to seven players and nine internal edges

The [previous bound](../eleven-excess/) requires $2e\ge s+11$ and $e\ge9$ for a strict improvement with $s$ survivors and $e$ internal live edges. Here [OddKernel.sole_equality](TipLimit.lean) shows that equality $2e=s+11$ reduces to only **seven survivors with nine internal live edges**. This applies with any number of detached pairs. It does not say that equality is attainable.

[OddKernel.narrow_all](TipLimit.lean) gives a new equivalence for the original all-odd measurable problem. A counterexample exists exactly when there is an improving weighted binary table satisfying the predicate `Narrow`. The following are among its conditions.

* The live graph is connected. Every nonempty independent set has strictly more neighbours than vertices. No deletion of a positive even number of survivors can tie the score after adjusting the common pair bias, with the remaining rows and original inputs retained.
* Each degree-two vertex has a neighbour of degree at least three. Adjacent degree-two vertices have a common third neighbour.
* In addition to the preceding bounds, $9s\le8e$.

The new witness can change the dice and rows. It can be chosen with at least the original payoff. The statement allows randomized binary rows. It does not assert that an arbitrary improving table already satisfies the density bound.

## Proof

[TipReduce](TipReduce.lean) alternates deletion of even sets with the [chain compression](../adjacent-chain/). Removing $2r$ players costs at least $r$ internal edges by positive degree. Rerouting a chain strictly reduces the internal edge count while keeping the team size. Thus these operations terminate. An isolated triangle cannot improve the benchmark because the even complement can be detached.

[TipDensity](TipDensity.lean) counts incidences. If $B$ denotes the number of degree-two vertices and $D$ the sum of the other degrees, then $B\le D$, $3(s-B)\le D$ and $2e=2B+D$. These imply $9s\le8e$. At equality in the earlier edge-end bound, the operations preserve that equality. The resulting team has $s\le8$ and $e\ge9$, hence $s=7$ and $e=9$.

The reverse implication uses the original measurable realization of a weighted witness. Seven survivors in this result may be part of a larger team, and the score need only improve the benchmark. This differs from the [ten-input theorem for an optimal profile in the seven-player game](../ten-core/). The exact value is open.

## Verification

Use a built Mathlib v4.33.1 checkout on Linux with Lean 4.33.1 and the [pinned supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice). From Mathlib run

```bash
lake env bash /absolute/path/to/narrow-odd/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

The [manifest](sources.tsv) contains 618 modules. After checking dependency hashes, we built four extension modules in a fresh directory on compiled dependencies. See [10 axiom checks](verification.txt) and the [all-odd and seven-player type checks](CheckTipLimit.lean).

Liuning Peng with OpenAI Codex assistance in mathematics, formalization and verification. Uses earlier work with Antigravity assistance on the finite graph reductions. See [credits](../README.md).
