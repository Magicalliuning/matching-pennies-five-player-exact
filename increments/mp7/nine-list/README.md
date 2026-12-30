# The nine-edge layout beside an isolated pair

This package contains [26,649 certified entries](NineSet.lean) for a five-player clique with one edge missing, in a seven-player least-support optimum. They include the [earlier 200](../support-classes/NineFirst.lean). Each entry encodes two local projection masks per vertex, using the [input conventions](../support-classes/MaskRows.lean). The new part has 25,215 entries handled by shared certificates and 1,234 by recursive case splits.

[MaskShare](MaskShare.lean) verifies a common covering state for a group of tuples whose two winning sets are each contained in the corresponding enlarged support after a specified synchronization. It checks both the active inputs and the unused coordinates. The [transition argument](../support-classes/MaskSuccessors.lean) and [relabelled comparison theorem](../support-classes/MaskClass.lean) preserve the independent biases and the two column bounds. [MaskBuckets](MaskBuckets.lean) propagates one successful certificate to the entire group. The other tuples use a tree of the [five-branch rule](../ordered-patterns/).

The precise conclusion is `Good nine nineSet`. For each entry, synchronizing a particular pair allows both expected scores to be attained or improved by a legal five-player binary strategy at all input biases. [Returning to the game](../support-classes/MaskReach.lean), this contradicts least-support optimality when a separate pair decodes the winning colour and the five-player projections cover the original winners.

## What remains

The [search CSV](candidates.csv) has 26,657 entries. Eight have no certificate here, with identifiers 213, 214, 230, 231, 2065, 6756, 19258 and 24142. The current theorems check the individual entries, their combined list and its length. The search filters and completeness up to relabelling are separate questions. **This count is not a theorem that only eight mathematical cases remain.** The two dense five-player cases and the full seven-player problem are open.

The search considers the simultaneous local projections with common forced labels, skips a forced monochromatic square or two mixed endpoints on a forced edge, and uses coordinate and colour symmetries. Tags use 0 for neither forced colour, 1 for heads and 2 for tails. The CSV columns H and D are the local heads support and the complement of the local tails support. Labels and point counts help reproduce the search. Only the Lean definitions determine the claimed bounds.

## Reproduction

From a built Mathlib v4.33.1 checkout on Linux, using Lean 4.33.1 and the [pinned supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice), run

```bash
lake env bash /absolute/path/to/nine-list/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

We checked the hashes of 646 dependencies and rebuilt 111 extension modules on compiled dependencies in a fresh directory. See [757-module manifest](sources.tsv), [113 axiom reports](verification.txt) and [type checks](CheckNineList.lean). To rerun the separate search, use `python3 search/recompute.py` with g++ supporting C++20. It compares the CSV and 109 generated modules. Search code is not trusted by the Lean checker.

Liuning Peng with OpenAI Codex assistance in mathematics, programming, formalization and checking. The state grouping was inspired by [ivillar's OEIS A224168 proof](https://github.com/lefttosolve2/open-math-agents/blob/36cbb3baebc6a86367ea94a1370d1c741461e5f4/proofs/oeis-a224168.lean). Uses earlier work with Antigravity assistance. See [credits](../README.md).
