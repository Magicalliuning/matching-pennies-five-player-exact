# Complete elimination of all 22 eleven-edge no-leaf seven-player graphs (`G00..G21`)

This increment eliminates **every surviving 11-edge no-leaf seven-player graph** (including all 4 tip-free `3333334` graphs with minimum degree 3) for the seven-player pairwise shared dice game (`matching-pennies-pairwise-shared-dice`, pure Mathlib Lean 4.33.1, standard axioms only, zero `sorry`/`admit`/`native_decide`). Combined with [`nine-closed`](../nine-closed/) and [`eleven-core`](../eleven-core/), **no no-leaf seven-player strategy on `≤ 11` live dice can beat the optimized benchmark `v₇`**.

## Summary of proved results

1. **Exact 22-graph canonical classification (`ElevenGraphData.lean`, `ElevenGraph.lean`)**:
   Reduces all surviving 11-edge no-leaf 7-vertex graphs under `ElevenGraph.Conditions` (`|live p| = 11`, `short p = ∅`, separated/closed tips, wide cuts, `|tips| ≤ 3`, tip attachment to `deg ≥ 4` hubs) via 5 base structural cases (`246` masks) to exactly **22 canonical graphs `G00..G21`** (`ElevenGraph.Conditions.classify`), including all 4 tip-free `3333334` graphs (`G00..G03`).
2. **10D SWAR Bernstein + parallel bitwise SOS analytic engine (`ElevenSWAR.lean`, `ElevenSWAR00.lean`–`ElevenSWAR11.lean`)**:
   Implements and proves sound (`ElevenSWAR.swar_bound`) a pure-kernel `W = 32` base-3 packed SWAR 10D Bernstein subdivision + witness-free parallel bitwise SOS certificate engine, closing all **12 analytic exceptions** across `G00..G21` (5 tip-free `3333334` exceptions in `ElevenSWAR00..04` and 7 tipped exceptions in `ElevenSWAR05..11`, including an exact `|Aut| = 8` symmetry reduction for `G10 code = 4`).
3. **Fast 10-bit sync mask engine, flat-context stream verifier, and DFS code coverage (`ElevenMask.lean`, `ElevenFreeBook.lean`, `ElevenFreeBridge.lean`)**:
   - Proves across all 22 graphs that every vertex has non-tip degree `≤ 4` (`tipInfo_nonTip_deg_le_4`), so `Wire.remaining_tip` unconditionally forces `freeDeg ≤ 4` for every valid forced/free edge assignment (`tipOK_freeE_le_4`), bringing every vertex within `FreeOptions.selected` / `FreeOptions.single` / `FreeLocal.plain_of_no_incidence`.
   - Eliminates all **67,493 canonical winning tables** across `G00..G21` (`ElevenCertsG00.lean`–`ElevenCertsG21.lean`): `65,678` packed 78-bit single-leaf 7-player wire certificates, `1,803` extended `Proof7` (`.merge`/`.order`) and cross-diagonal ordering-cycle certificates, and the `12` SWAR analytic exceptions, with complete `Aut(G_g) × Z₂` coverage over all `22 × 3¹¹` edge codes verified via edge-pruned `checkCodeDFS`.
4. **Top-level reduction theorems (`TwelveCore.lean`, `CheckTwelve.lean`)**:
   - `Seven.ElevenGraph.eleven_noleaf_impossible`: no least-support 7-player optimum beating `v₇` can have `(live p).card = 11` and `Wire.short p = ∅`.
   - `Seven.Twelve.twelve_cases`: any least-support 7-player optimum beating `v₇` must lie in one of two remaining branches:
     - a **no-leaf network with `≥ 12` live dice** (`12 ≤ (live p).card ∧ Wire.short p = ∅ ∧ SignedPair.terminal p t Finset.univ`), or
     - an **isolated pair plus complete `K₅`** (`(live p).card = 11 ∧ DenseFive.Critical p t ten DenseFive.tenTags`).
   - `Seven.Residual.twelve_iff` and `Seven.Residual.seven_twelve_iff`: exact two-way equivalence with `IsGreatest (groupPairsValues ((7 - 3) / 2)) (value 7)`.

## Honest Scope & Remaining Open Bottlenecks

This increment is **author-side verified** in a clean empty directory on Lean 4.33.1 / Mathlib v4.33.1 (`-DwarningAsError=true`, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) and published in this repository (no upstream PR submitted or merged; problem remains open). Two genuinely hard structural bottlenecks remain for full closure of the 7-player exact value conjecture:

1. **Isolated pair + complete `K₅` (`(live p).card = 11`, `DenseFive.Critical p t ten DenseFive.tenTags`)**:
   Each of the 5 vertices in `K₅` has 4 incident edges and 60 legal monotone core gates (up to `60⁵ = 777,600,000` raw table combinations, ~`298M` after basic symmetry) with zero tips and high-dimensional symmetry; closing this branch requires a new structural or algebraic collapse rather than table-by-table enumeration.
2. **Dense no-leaf networks on `≥ 12` live dice**:
   Once `|live p| ≥ 12`, vertices routinely reach `freeDeg = 5` or `6` (beyond the `n ≤ 4` catalog in `FreeOptions`, where `freeBook 5` alone has thousands of monotone gates), and the number of surviving canonical graphs and forced-colour codes grows rapidly (`12..21` edges); closing `≥ 12` edges requires a uniform graph-independent upper bound or projection argument rather than graph-by-graph casework.

## Independent Replay

See [`verification.txt`](verification.txt) for exact Lean 4.33.1 build metrics, SHA-256 checksums, and `#print axioms` output. To replay all 1,143 modules from source against a pinned upstream shared-dice directory:

```bash
export LEAN_PATH=/path/to/mathlib4/olean/paths
./replay.sh /path/to/pinned/shared-dice-dir
```
