# Four disjoint groups of inputs suffice for seven explicit five-player cases

The success patterns of a fixed table can be easier to bound than the table itself. Pick four pairwise disjoint groups of input coordinates. Compute one bit from each group, with arbitrary Boolean rules. Suppose that

* a heads win forces all four bits to be one, and
* a tails win forces the first bit to be zero and at most one of the other three bits to be one.

The four bits are independent, with biases $q,x,y,z$. The two win probabilities therefore satisfy

$$H\le qxyz,\qquad T\le(1-q)(1-xy-xz-yz+2xyz).$$

[BundleLaw](BundleLaw.lean) proves the factorization and combines it with the [earlier triangle estimate](https://github.com/Magicalliuning/math-research-supplements/blob/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice/K3WGM.lean). This is sufficient to bound the payoff after appending any number $k$ of independent pairs at one bias by the optimized triangle plus $k+1$ pairs. The four groups can vary with the table. No recovery of all input bits is needed.

[BundleProject](BundleProject.lean) gives a test based on projections of the heads event onto each group. [BundleEight](BundleEight.lean) also permits switching the two colours. The checker inspects all 256 assignments with Lean kernel reduction.

## Concrete cases

[BundleTests](BundleTests.lean) lists each gate and each certificate. Vertices use labels 0 to 4. The surviving edges have indices 0 to 7 in lexicographic endpoint order. A local input list gives the bit positions in the truth-table index, least significant first.

| Missing edges | Certified tuples |
| --- | --- |
| $(0,1),(0,2)$ | p144, p181, p206, p217, p266, p398 |
| $(0,1),(2,3)$ | m497 |

The names refer to the explicit tuples in this package. No completeness or orbit-count claim is needed. The theorem covers these seven tuples for all independent biases, including degenerate ones. [BundleLift](BundleLift.lean) extends the test to any injection of these eight coordinates into the ambient dice. It suffices that every positive-mass survivor win in each colour implies a win in that colour for the indicated tuple. Unused dice, crossing dice and privately randomized rows remain allowed. This leaves other tables on both graphs open.

## Replay

Use Lean 4.33.1, Mathlib v4.33.1 on Linux and the [shared-dice supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice) at the link. From Mathlib run

```bash
lake env bash /absolute/path/to/bundle-test/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

[CheckBundle](CheckBundle.lean) includes a seven-player specialization. Six modules were rebuilt in an empty directory with compiled dependencies, with [18 axiom queries](verification.txt). The full [manifest](sources.tsv) lists 413 modules.

Liuning Peng with OpenAI Codex assistance in derivation, search, formalization and checking. The starting gate enumeration and earlier triangle bounds involved Antigravity assistance. See [original credits](../README.md).
