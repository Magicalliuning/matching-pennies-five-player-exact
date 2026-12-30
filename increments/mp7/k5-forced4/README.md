# Elimination of 19 of the 30 `K₅` forced-colour classes (`f ≥ 4` plus `42, 51`)

This increment eliminates **19 of the 30** forced-colour classes in the isolated-pair + complete `K₅` branch (`DenseFive.tenTags`, 11 live dice) for the seven-player pairwise shared dice game (`matching-pennies-pairwise-shared-dice`, pure Mathlib Lean 4.33.1, standard axioms only, zero `sorry`/`admit`/`native_decide`): **all 17 classes with at least 4 forced edges (`f ≥ 4`)** plus **the 2 zero-star 3-forced-edge classes `42, 51`**. Combined with [`twelve-core`](../twelve-core/), any least-support seven-player optimum beating the optimized benchmark `v₇` must lie either in a **no-leaf network with `≥ 12` live dice**, or in one of the **11 remaining `f ≤ 3` `K₅` forced-colour classes** `tenTagsRem = [0, 1, 4, 5, 14, 30, 31, 33, 34, 39, 733]`.

## Summary of proved results

1. **19-class combinatorial orbit-routing cover (`TenActs.lean`, `TenGroup00.lean`–`TenGroup05.lean`, `TenIndex.lean`, `TenCourse00.lean`, `TenCourse01.lean`, `TenCourseAll.lean`)**:
   - Covers all 19 tags `tenTagsClosed19 = [42, 43, 51, 52, 116, 118, 127, 128, 146, 149, 751, 846, 855, 857, 1011, 1023, 2944, 2947, 3034]` (`DenseFive.all_ten19`), routing all `3,611` legal local gate tables into `1,522` `atlasB10` orbits: `1,510` directly refuted by wire/merge/order certificates and `12` explicit star tuples collected in `Bundles.Masks.tenExtra`.
   - Replaces brute-force `decide` checks on `Aut(K₅)` action validity with structural `hword_inj_of_valid` + precomputed 4-bit permutations (`TenActs.lean`, 3.46s).
2. **Sparse-9 contradiction & 5 combinatorial star proofs (`TenSparse9.lean`, `TenExtra.lean`)**:
   - Connects `NineFinal.omit_one_impossible` (`K₅ - e` closed) to `MaskValue.Proof` with `.order` steps (`TenSparse9.sparse9_contradiction`, `can_of_flex`, `Ord9Step`, `order9_sound`), certifying that any 9-edge sub-strategy forcing a winning witness yields a contradiction at `(live p).card = 11`.
   - Closes 5 of the 12 `tenExtra` stars directly by flexible-order combinatorial proofs (`t9474_can`, `t9476_can`, `t9643_can`, `t9674_can`, `t9714_can`).
3. **10D hybrid SWAR Bernstein + SOS + telescopic `K₃+K₂` boundary-face engine (`TenSWARBase.lean`, `TenSWARCore.lean`, `TenSWARML.lean`, `TenSWAR.lean`)**:
   - Combines four formally verified leaf bounds on `[0, 1]¹⁰` at scale `S = 2²⁶` (`W = 32` bits per lane, `3¹⁰ = 59,049` base-3 lanes + `2¹⁰ = 1,024` multilinear lanes):
     - `leafLin`: 1024-corner AM-GM linear bound `u² H + (1 - u)² T ≤ v_lo`;
     - `leafHT`: 6-mode shifted hyperbola bound `H T + (b/256) M ≤ rhs` with 2-round witness-free parallel bitwise `(1 - 2 t_k)²` SOS (`sosApply20`);
     - `leafTan`: exact 5-chunk `mulVFloor` + 6-axis telescopic boundary tangent reduction onto certified 4D `K₃ + K₂` boundary faces (`k3_k2_face_nonneg` / `k3_k2_face_dual_nonneg`, proved via Maclaurin + Cauchy-Schwarz);
     - `pruneOrd`: order-cone pruning from verified `Aut(K₅)` edge-permutation symmetries (`sym_pair_le`, `sym_s3_sort`, `sym_s4_sort`, `sym_d5_min`) and `Ord9Step` sparse-9 bias-order inequalities.
   - Zero-leak `SWARCut` bottom-up tree decomposition (`checkTree_of_cut`, `checkSWAR_of_cut`) + tail-recursive path walkers (`walkB`, `walkP`, `walkML`) eliminate all **7 remaining analytic exceptions** across 50 pure-kernel modules (`7,565` 10D leaves, `46` `Ord9Step` proofs, `22` `K₃ + K₂` faces, max RSS `4.26 GB`):
     - `TenSWAR9710` (`282` leaves, `1` face, `S₄` + `24` `Ord9Step`s)
     - `TenSWAR9668` (`305` leaves, `1` face, `S₃` + `15` `Ord9Step`s)
     - `TenSWAR9662` (`524` leaves, `1` face, `D₅`)
     - `TenSWAR8947` (`920` leaves, `2` faces, `Z₂`)
     - `TenSWAR9673` (`1,544` leaves, `6` faces, `Z₂²` + `4` `Ord9Step`s)
     - `TenSWAR9666` (`1,611` leaves, `3` faces, `S₄`)
     - `TenSWAR9667` (`2,379` leaves, `8` faces, `Z₂` + `3` `Ord9Step`s)
4. **Top-level reduction theorems (`K5Forced4.lean`, `CheckK5Forced4.lean`)**:
   - `Seven.K5Forced4.ten_forced4_refine`: refines `DenseFive.Critical p t ten DenseFive.tenTags` (30 classes) to `DenseFive.Critical p t ten tenTagsRem` (11 classes).
   - `Seven.K5Forced4.k5_forced4_cases`: any least-support 7-player optimum beating `v₇` either has `≥ 12` live dice with no leaves and terminal signed pairs, or has `11` live dice in `DenseFive.Critical p t ten tenTagsRem`.
   - `Seven.Residual.k5_forced4_iff` and `Seven.Residual.seven_k5_forced4_iff`: exact two-way equivalence with `IsGreatest (groupPairsValues ((7 - 3) / 2)) (value 7)`.

## Honest Scope & Remaining Open Frontier

This increment is **author-side verified** in a clean empty directory on Lean 4.33.1 / Mathlib v4.33.1 (`-DwarningAsError=true`, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) and published in this repository (no upstream PR submitted or merged; problem remains open). Two genuinely hard mathematical bottlenecks remain for full closure of the 7-player exact value conjecture:

1. **The 11 remaining `f ≤ 3` `K₅` forced-colour classes (`tenTagsRem = [0, 1, 4, 5, 14, 30, 31, 33, 34, 39, 733]`)**:
   While the 6 remaining `f = 3` classes (`30, 31, 33, 34, 39, 733`) have modest table counts (producing 27 open star orbits), the lower-forced classes explode combinatorially (`f = 2`: `345K` tables; `f = 1`, `tag = 1`: `5.4M` tables; `f = 0`, `tag = 0`: `60⁵ = 777.6M` raw tables, ~`298M` after basic symmetry). Closing `f ≤ 2` requires a structural/algebraic collapse rather than table-by-table enumeration.
2. **Dense no-leaf networks on `≥ 12` live dice**:
   There are 286 unlabeled narrow no-leaf 7-vertex graphs with `12..21` edges up to `K₇`; vertices routinely reach `freeDeg = 5` or `6` (beyond the `n ≤ 4` catalog), and simple `128 H T` upper bounds are obstructed (`0.61968 > 0.61914`). Closing `≥ 12` edges requires a uniform graph-independent upper bound or projection argument.

## Independent Replay

See [`verification.txt`](verification.txt) for exact Lean 4.33.1 build metrics, SHA-256 checksums, and `#print axioms` output. To replay all 1,211 modules from source against a pinned upstream shared-dice directory:

```bash
export LEAN_PATH=/path/to/mathlib4/olean/paths
./replay.sh /path/to/pinned/shared-dice-dir
```
