# Certified relabelling and lookup for the nine-edge layout

This is the comparison step between the [forced label reduction](../tag-classes/) and the [list of individual certificates](../nine-list/). The proof works at the two local winning supports and transports each comparison to the actual biases. The finite comparison of all choices of local rows is a further step.

[OrbitReturn.remaining_pattern](OrbitReturn.lean) shows what a completed comparison gives. If every row combination allowed by the verified labels maps to a certified tuple or one of a specified list of exceptions, then a least optimal table with a decoding pair must have its original two winning supports included in a relabelled exception. The conclusion includes the original-coordinate frame, the two colour choices, the input permutation and the impossibility of a successful synchronized realization for this exception.

[OrbitMove](OrbitMove.lean) verifies local comparisons on at most sixteen words per gate. [OrbitAction](OrbitAction.lean) combines the comparisons into an implication between states. The 24 vertex and colour changes used for $K_5$ minus a link are checked on the full local books. [OrbitMap](OrbitMap.lean) reads the proposed action from a finite table. Every used row is checked, so the correctness of the arithmetic used for indexing is not assumed.

[OrbitStore](OrbitStore.lean) gives a checked interface to the earlier 26,649 bounds and [eight exceptional tuples](NineExtra.lean). The stored fields are compared with the original Lean lists. An index always returns either a previously covered tuple or an explicit exception. [OrbitCourse](OrbitCourse.lean) permits the remaining comparison to be split into intervals, with a theorem that every admissible combination has an index.

No theorem here asserts that eight cases suffice before the intervals are checked. The seven-player optimum remains open.

## Reproduction

Use Lean 4.33.1 and a built Mathlib v4.33.1 checkout on Linux with the [pinned supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice). From Mathlib run

```bash
lake env bash /absolute/path/to/orbit-classes/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

After verifying the dependency hashes we built 41 modules in a fresh directory on compiled dependencies. See [804-module manifest](sources.tsv) and [30 axiom checks](verification.txt).

Liuning Peng with OpenAI Codex assistance in mathematics, formalization and checking. The method continues the [state comparison](../support-classes/) inspired by [ivillar's OEIS A224168 proof](https://github.com/lefttosolve2/open-math-agents/blob/36cbb3baebc6a86367ea94a1370d1c741461e5f4/proofs/oeis-a224168.lean). Uses earlier work with Antigravity assistance. See [credits](../README.md).
