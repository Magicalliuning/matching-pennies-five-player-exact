# Comparing two biases before reassigning the inputs

For an input vector $x$ let $\sigma x$ swap bits $i,j$. If $p_i\ge p_j$, the assignment with $(x_i,x_j)=(1,0)$ has at least as much probability as its partner with $(0,1)$. This statement holds for each choice of the other bits, including at degenerate biases.

[ShiftLaw](ShiftLaw.lean) uses this comparison separately for the two winning events. Suppose an old win is absent from a proposed new event. It can be moved to its swapped partner if the old assignment had orientation $(0,1)$, the partner is present in the new event, and the partner was absent from the old event. The last condition prevents double counting. The comparison follows by summing over the two orientations. The two events may move different subsets of their wins.

[ShiftCheck](ShiftCheck.lean) combines two such certificates. For each possible order of $p_i,p_j$, the target is a new set of local rows using at most seven distinct pairs. The two target networks need not coincide. The [compression theorem](../rewiring/) therefore bounds the original score for every choice of independent biases and any number of detached pairs.

## Coverage

[ShiftAll](ShiftAll.lean) proves 101 additional bounds on the same [candidate list](../rewiring/list.csv). The [updated CSV](shift-list.csv) preserves all previous identifiers. The two new index fields specify the coordinates compared. Both possible orders are verified. An empty index means no new certificate here.

| Graph | Search list | Earlier direct reassignment | New comparisons | Total certified | Remaining entries |
| --- | ---: | ---: | ---: | ---: | ---: |
| $K_5-P_3$ | 76 | 18 | 20 | 38 | 38 |
| $K_5-2K_2$ | 190 | 36 | 81 | 117 | 73 |

The counts concern this particular search list. Lean verifies the bounds for the displayed lists of tables. It does not certify that the search list is exhaustive. The two graph cases and the seven-player value remain open.

## Verification

Use Lean 4.33.1 with a built Mathlib v4.33.1 checkout on Linux. From Mathlib, using the [linked version of the shared-dice supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice), run

```bash
lake env bash /absolute/path/to/shift-test/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

The [manifest](sources.tsv) lists 462 modules. The author rebuilt 22 modules in a fresh directory with compiled dependencies and checked [110 axiom reports](verification.txt). [CheckShift](CheckShift.lean) includes the earlier 54 cases in an ambient seven-player specialization.

For the exploratory search and code generation, run `python3 search/recompute.py` with g++ supporting C++20. The first pass shifts all eligible assignments in either or both winning events. The second pass searches for consistent individual moves and tests the resulting incidences. The generator checks that every new case belongs to the previous unresolved list. Lean checks the final certificates independently of the search.

Liuning Peng with OpenAI Codex assistance in derivation, search, checking and writing. See [the earlier enumeration and attribution](../rewiring/) and [original credits](../README.md).
