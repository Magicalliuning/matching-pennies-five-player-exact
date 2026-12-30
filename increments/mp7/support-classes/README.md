# Checking both dense five-player layouts at a seven-player optimum

[MaskWitness](MaskWitness.lean) gives an equivalence for the original seven-player measurable question, preserving all tests in [SyncWitness](../sync-seven/SyncWitness.lean). A strictly improving game implies a finite witness of one of the following types.

* A least-support optimum without a leaf, on at least ten live edges. Every signed pair deletion fails.
* An isolated pair and the five-player clique minus one edge.
* An isolated pair and the full five-player clique.

Both paired cases require a tuple of pairs of local monotone projections with consistent forced labels that passes **every** diagonal obstruction. The reverse direction constructs a measurable improvement from the full witness. The support tests alone are necessary conditions. The exact value remains open.

## Finite data and the return to the game

1. [MaskFrame](MaskFrame.lean) builds both labellings. The ten positions in order are 02, 03, 04, 12, 13, 14, 23, 24, 34, 01. Position 9 is unused on the nine-edge layout. The rows and their input order are in [MaskRows](MaskRows.lean).
2. [MaskExtract](MaskExtract.lean) uses the [local projection theorem](../local-projections/). Every opposite pair of positive-mass winners has a directed difference at each player. At a least optimum, each incidence can be the sole directed difference at its vertex. These facts give two local truth tables on every row, one containing the projected heads wins and one whose **zeroes** contain the projected tails wins.
3. A pair of live inputs is synchronized. [MaskTree](MaskTree.lean) checks sets encoded as natural numbers, with one bit per input configuration. Leaves check local visibility and separation, via [MaskLeaf](MaskLeaf.lean) and [MaskWire](MaskWire.lean). Each step either handles both orders of two biases, or handles the equal-bit restriction and four fixed-bit restrictions. The [ordered choice theorem](../ordered-patterns/) is what permits the latter rule.
4. [MaskReach](MaskReach.lean) proves that any successful comparison of the restricted supports with legal five-player rows contradicts optimality. The pair die and the five reconstructed rows would give a strictly better **measurable seven-player** strategy.

## Reusing a state

[MaskClass](MaskClass.lean) stores both supports and the set of active coordinates. A permutation may exchange the two colours by complementing every input and reversing the output labels. Reindexing and possibly complementing the independent biases transports both expectations. Inclusion in the two new winning sets is sufficient for a one-way implication. For equality, admissibility of a local assignment is equivalent in both directions after relabelling.

[MaskSuccessors](MaskSuccessors.lean) proves that the five children are carried to the corresponding children under the same change of coordinates. Fixed values flip when colours flip. [MaskReuse](MaskReuse.lean) applies this to both layouts and includes the unused-coordinate condition. The method was inspired by the class-invariant transitions in [ivillar's Lean proof of OEIS A224168](https://github.com/lefttosolve2/open-math-agents/blob/36cbb3baebc6a86367ea94a1370d1c741461e5f4/proofs/oeis-a224168.lean). No OEIS source code is imported here.

## Examples and scope

[NineFirst](NineFirst.lean) and [TenFirst](TenFirst.lean) contain 200 checked entries each. An entry supplies five local pairs, two indices, and a certificate. The index of a local pattern is little endian. Each listed tuple and all its refinements under the stated hypotheses are excluded from the paired optimum. **The lists are partial.** Their lengths do not imply that many distinct symmetry classes. No numerical search is used for the implication.

## Reproduction

Use a built Mathlib v4.33.1 checkout on Linux with Lean 4.33.1 and the [pinned shared-dice supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice). From Mathlib run

```bash
lake env bash /absolute/path/to/support-classes/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

The [manifest](sources.tsv) lists 649 modules. We checked dependency hashes and built 19 extensions in a fresh directory on compiled dependencies. See [39 axiom checks](verification.txt) and [type and length checks](CheckMasks.lean).

Liuning Peng with OpenAI Codex assistance in mathematics, generation, formalization and checking. Based in part on earlier work with Antigravity assistance. See [credits](../README.md).
