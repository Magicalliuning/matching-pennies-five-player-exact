# Compressing repeated links in a new assignment of the dice

Fix any finite set of independent Bernoulli inputs and two score functions $F,G$ with values in $[0,1]$. Assign each input to a pair of players. Several inputs may go to the same pair. Let $S$ be a set of survivors.

**Separation condition.** For each $x$ with $F(x)>0$ and each $y$ with $G(y)>0$, every player of $S$ must be incident to an assigned input where $x$ and $y$ differ.

[Bundles.rewire](Rewire.lean) proves that one binary die per distinct pair suffices to attain both lower bounds $\mathbb E F$ and $\mathbb E G$ for the two unanimity probabilities on $S$. Other pairs can be made deterministic. [Bundles.realize](Rewire.lean) pads the survivors with any number of pairs and returns a legal measurable profile in the original game. The assignment can differ from the incidence pattern that originally produced $F,G$.

## Why compression preserves both scores

[TwoPatterns](TwoPatterns.lean) selects two possible inputs and a mixing probability for two simultaneous expectation bounds. [BundleMerge](BundleMerge.lean) and [BundleCompress](BundleCompress.lean) apply this selection to an entire group of inputs assigned to one pair at a time, averaging over all other random variables. Each group is replaced by a binary choice between two patterns. Both endpoints see the same choice. Separation still holds on the selected patterns. Each survivor announces heads exactly when its local observations are consistent with a positive $F$ input.

For five survivors and at most seven distinct links, this reduces the upper bound to [SevenEdge5.five_liveIn_ge_eight](https://github.com/Magicalliuning/math-research-supplements/blob/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice/SevenEdge5.lean). In particular [rewire_five](RewireFive.lean) rules out strict improvement for every number of detached pairs.

## Two eight-edge graphs

[RoutesAll](RoutesAll.lean) proves the bounds for each listed table for all independent biases, including degenerate ones. [RewireCheck](RewireCheck.lean) checks both the visibility of each new row and preservation of both winning events on all 256 binary assignments.

| Graph | Rows in search list | Previously certified | Certified by reassignment | Additional | Unresolved in this list |
| --- | ---: | ---: | ---: | ---: | ---: |
| $K_5-P_3$ | 76 | 6 | 18 | 12 | 58 |
| $K_5-2K_2$ | 190 | 1 | 36 | 35 | 154 |

All [seven previous cases](../bundle-test/BundleTests.lean) occur among the 54. The earlier names are reused in the proofs. A row here is a tuple of five local gates. The [CSV](list.csv) gives the gate tables, both coverage flags, number of distinct links and a new assignment when available. Pair labels in the last column are the new endpoints for the eight original signals in order. Vertices are 0 through 4. Order the original edges lexicographically after deleting $(0,1),(0,2)$ for **path** or $(0,1),(2,3)$ for **matching**. Within each gate the first incident signal is the least significant bit of its truth table index.

**Scope.** Lean proves the 54 individual bounds and the two list theorems. The selection and completeness of the 266 candidates are outside this proof. The 212 remaining entries are a search list, not a proved count of all unresolved equivalence classes. Both graphs remain open.

## Reproduction

Use Lean 4.33.1, Mathlib v4.33.1 on Linux and the [pinned shared-dice supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice). From the Mathlib checkout run

```bash
lake env bash /absolute/path/to/rewiring/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

The [full manifest](sources.tsv) contains 441 modules. The author checked the dependency source hashes and rebuilt 17 modules in an empty directory on compiled dependencies, including [69 axiom queries](verification.txt) and [an ambient seven-player check](CheckRouted.lean).

To reproduce the exploratory enumeration, run `python3 catalog/recompute.py` on Linux with g++ supporting C++20. It regenerates the CSV and all ten route-list modules, then compares them byte for byte. See [method and limitations](catalog/README.md).

Liuning Peng with OpenAI Codex assistance in mathematics, programming, proof development and checking. Based on earlier gate enumeration and the five-player seven-edge argument developed with Antigravity assistance. See [credits](../README.md).
