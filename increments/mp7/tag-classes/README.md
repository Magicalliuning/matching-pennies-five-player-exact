# An exhaustive forced-colour reduction for the two paired layouts

[LabelWitness](LabelWitness.lean) retains both directions of the measurable seven-player test. In a least-support monotone binary optimum that improves the proposed value, either the no-leaf case remains or we can label the five players outside an isolated pair as follows.

* With one link missing, [nine_reduced](NineTags.lean) leaves a list of 62 forced-colour strings.
* With all ten links present, [ten_reduced](TenTags.lean) leaves a list of 30 strings.

These counts concern the **labels**. A string may allow many combinations of local rows. In particular the all-free string on the clique is still present. No conclusion about the exact value follows from the string counts alone.

## Labels and hypotheses

Use positions 02, 03, 04, 12, 13, 14, 23, 24, 34, 01. The missing edge, when present as an unused coordinate, is in the last position. With a chosen orientation of the two unanimous events the label of a live input is

* 1 if it is always high on the first event,
* 2 if it is always low on the second event,
* 0 if neither condition holds.

The local projection lists exclude a simultaneous label 3 on these graphs. Unused positions have label 0. The code is the sum of each label times $3^j$ for its zero-based position $j$. See the [nine-edge codes](NineKeys.lean) and [ten-edge codes](TenKeys.lean).

[LabelOrder](LabelOrder.lean) takes the two local projections in either orientation. [LabelBlock](LabelBlock.lean) transports the input biases and the old decoding pair through colour exchange. The strict diagonal obstruction thus applies to the signed projections. [LabelPerm](LabelPerm.lean) chooses a minimum code among the permitted vertex labellings and orientations.

[LabelGuard](LabelGuard.lean) uses the earlier [forced square exclusion](../seven/src/SquareCorner.lean) and [forced endpoint property](../seven/src/Projection.lean). A forced edge needs an endpoint with no other input forced in the opposite direction. Four edges forming a square cannot all require the same colour.

[LabelScan](LabelScan.lean) checks a witness for each rejected code, with all $3^9$ and $3^{10}$ positions covered in intervals. A rejection must supply a smaller relabelling, an empty bucket, a monochromatic square or incompatible forced endpoints. The table of possible successors is generated from the verified [local projection buckets](../eight-inputs/RouteBucket.lean). [LabelCases](LabelCases.lean) preserves actual positive-mass winners in the chosen labelling. Proving coverage by the [nine-edge list](../nine-list/) requires an additional row-by-row comparison.

## Reproduction

Use Lean 4.33.1 with a built Mathlib v4.33.1 checkout on Linux and the [pinned supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice). From Mathlib run

```bash
lake env bash /absolute/path/to/tag-classes/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

The [manifest](sources.tsv) lists 760 modules. We checked dependency hashes and built 114 extensions in a fresh directory on compiled dependencies. See [128 axiom queries](verification.txt) and [original-type checks](CheckLabels.lean).

Liuning Peng with OpenAI Codex assistance in mathematics, generation, formalization and checking. Uses earlier results with Antigravity assistance. See [credits](../README.md).
