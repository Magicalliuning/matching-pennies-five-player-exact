# A two-input reduction for the five-survivor bound

The [list theorem](CellList.lean) proves the upper bound for all 266 distinct gate tuples on the [original search list](../rewiring/list.csv). [The updated CSV](cell-list.csv) preserves the identifiers and records which argument proves each entry.

| Graph on five vertices | Direct reassignment | Bias comparison | Two-input reduction | Total | Entries left in this list |
| --- | ---: | ---: | ---: | ---: | ---: |
| $K_5-P_3$ | 18 | 20 | 38 | 76 | 0 |
| $K_5-2K_2$ | 36 | 81 | 73 | 190 | 0 |

For every entry, all eight independent biases are arbitrary. Writing $H,T$ for the probabilities of the two winning events, for every $k\ge0$ and common pair bias $a$ the theorem bounds $\min(a^k H,(1-a)^k T)$ by the greatest value in the triangle-and-pairs candidate set with $k+1$ pairs. The theorem `covered` also applies if the original wins on five survivors, on positive-mass inputs, imply the two specified events on eight distinct dice. See `covered_seven` for the one-pair specialization.

**Scope.** The proof verifies the list lengths, distinctness and all bounds. Whether these entries suffice for arbitrary strategies on the two graphs requires a separate argument. The exact seven-player value remains open.

## Reducing two independent inputs to one selector

[Cell.select](CellChoice.lean) works for any finite family of independent binary inputs and two real score functions. Fix two different coordinates and average the other inputs for each of the four joint patterns. The two original expectations are a convex combination of the resulting four points in the plane. The [two-pattern lemma](../rewiring/TwoPatterns.lean) selects two distinct patterns and a new mixing bias so that neither expected score decreases. A single binary selector now chooses between those patterns.

[Cell.two_cases](CellCases.lean) specializes this to separated events on eight inputs for five players. Four of the six possible pairs of patterns fix a bit. They leave at most seven links and are handled by [the reassignment argument](../rewiring/). Only the pairs $00,11$ and $01,10$ need further checks. [CellCheck](CellCheck.lean) supports direct reassignment, [bias comparisons](../shift-test/) and another round of pattern selection. Each leaf checks both winning events and local visibility. The check also permits new local gates that are not monotone.

The resulting [111 additional bounds](CellAll.lean) combine with the first 54 and the next 101. Duplicate gate tuples are excluded by checking that a numerical code of the five truth tables never repeats.

## Verification

Use Lean 4.33.1 and a built Mathlib v4.33.1 checkout on Linux with the [pinned shared-dice supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice). From Mathlib run

```bash
lake env bash /absolute/path/to/cell-pairs/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

The [manifest](sources.tsv) has 488 modules. We checked dependency hashes and rebuilt 27 extension modules in two fresh directories on compiled dependencies. The last two followed a recursion-limit adjustment for list lengths. See [128 axiom checks](verification.txt) and [type checks](CheckCells.lean).

For the separate certificate search, run `python3 search/recompute.py` with g++ supporting C++20. It recomputes the two earlier searches, finds the two-input certificates and compares the CSV and 21 generated Lean files byte for byte. Lean verification is independent of the generator.

Liuning Peng with OpenAI Codex assistance in mathematics, search, formalization and checking. Based on the earlier enumeration and the seven-edge five-survivor bound developed with Antigravity assistance. See [credits](../README.md).
