# Complete elimination of all 24 `f ≥ 3` `K₅` forced-colour classes (`atlasB10` 100% closed)

This increment eliminates **all 5 remaining 3-forced-edge `K₅` forced-colour classes** (`DenseFive.tenTagsClosedF3 = [14, 31, 34, 39, 733]`) in the isolated-pair + complete `K₅` branch (`11` live dice) for the seven-player pairwise shared dice game (`matching-pennies-pairwise-shared-dice`, pure Mathlib Lean 4.33.1, standard axioms only, zero `sorry`/`admit`/`native_decide`).

Combined with [`k5-forced4`](../k5-forced4/) (which closed all `17` classes with `f ≥ 4` plus the `2` zero-star `f = 3` classes `42, 51`), **all 24 of the 30 `K₅` forced-colour classes with `f ≥ 3` forced edges — 100% of `atlasB10.txt` (`1,522 + 8,201 = 9,723` distinct `Aut(K₅) × Z₂` orbits)** — are now formally eliminated. Any least-support seven-player optimum beating the optimized benchmark `v₇` must therefore lie either in:
- a **no-leaf network with `≥ 12` live dice** (`12 ≤ (live p).card ∧ Wire.short p = ∅ ∧ SignedPair.terminal p t Finset.univ`), or
- one of the **6 remaining low-forced (`f ≤ 2`) `K₅` classes** `tenTagsF2 = [0, 1, 4, 5, 30, 33]` (`f = 2` on `4, 5, 30, 33`; `f = 1` on `1`; `f = 0` on `0`).

*(Clarification on `f`-counts: exact base-3 decoding of `tenTags` gives `17` classes with `f ≥ 4`, `7` classes with `f = 3` (`14, 31, 34, 39, 42, 51, 733`), `4` classes with `f = 2` (`4, 5, 30, 33`), `1` class with `f = 1` (`1`), and `1` class with `f = 0` (`0`), summing to all `30` classes in `DenseFive.tenTags`.)*

## Summary of proved results

1. **Subset higher-dimensional `K₃ + K₂` boundary-face extension (`TenSWARSub.lean`)**:
   - Generalizes `TenSWAR.checkFace` to `TenSWARSub.checkFaceSub`, certifying `H ⊆ H_{K₃+K₂}` and `T ⊆ T_{K₃+K₂}` on boundary faces with `0 ≤ f.bnd.length ≤ 6` pinned axes (handling dummy/subset extra axes on 5D, 6D, and 7D faces via monotonicity of `H T / (H + T)`, `ht_mono`, and 4-bit marginal factorization `sum_B2n_four_bits`).
   - Reuses the full `TenSWAR` executable verifier (`checkTree`, `checkSWAR`, `SWARCut`, `checkSWAR_of_cut`, `walkB`/`walkP`/`walkML`) without duplicating the core SWAR engine, and adds `sparse9_direct_impossible` for direct `bound ≤ 9` proofs without edge gluing.
2. **5-class combinatorial orbit-routing cover (`TenF3Extra.lean`, `TenF3Group00.lean`–`TenF3Group33.lean`, `TenF3Index.lean`, `TenF3Course00.lean`–`TenF3Course21.lean`, `TenF3CourseAll.lean`)**:
   - Routes all **`16,225` legal local gate tables** across `tenTagsClosedF3 = [14, 31, 34, 39, 733]` (`14`: `7,500`; `733`: `3,600`; `34`: `3,000`; `31`: `1,500`; `39`: `625`) via `TenActs.tenActions` into `8,201` distinct `atlasB10` orbits (`TenF3Index`, balanced binary `combine` tree): `8,152` directly refuted by wire/merge/order certificates (`TenF3Group00`–`TenF3Group33`, ~240 orbits each) and **`49` explicit star tuples** in `Bundles.Masks.tenF3Extra` (`DenseFive.all_tenF3`).
3. **21 combinatorial star proofs (`TenF3Comb.lean`)**:
   - Eliminates `20` of the `49` stars directly by flexible-order `Can` certificates (`TenSparse9.can_of_flex`: `517, 3355, 3710, 3735, 3815, 4607, 4620, 4885, 4914, 4915, 4929, 4944, 5525, 5529, 5544, 7647, 9114, 9116, 9119, 9310`) and `1` star (`3380`) directly by `TenSWARSub.sparse9_direct_impossible`.
4. **28 analytic 10D hybrid SWAR exceptions (`TenF3SWAR*.lean`, 148 modules)**:
   - Eliminates all **28 remaining analytic stars** (`0, 55, 57, 64, 250, 515, 3760, 3840, 3855, 3857, 3887, 3888, 3890, 3953, 4509, 4825, 4895, 4899, 5125, 5185, 7645, 7656, 9113, 9171, 9176, 9463, 9471, 9472`) using `TenSWARSub.swar_sub_impossible` across `30,535` 10D leaves, `177` depth-2 `Ord9Step` bias-order proofs, `147` certified subset `K₃ + K₂` boundary faces (`3`–`6` pinned axes), and verified `Aut(K₅)` symmetries (`Z₂`, `Z₂²`, `S₃`, `S₃ × Z₂`, and trivial), with peak SWAR module RSS `4.22 GiB`.
5. **Top-level reduction theorems (`K5Forced3.lean`, `CheckK5Forced3.lean`)**:
   - `Seven.K5Forced3.ten_forced3_refine`: refines `DenseFive.Critical p t ten K5Forced4.tenTagsRem` (11 classes) to `DenseFive.Critical p t ten tenTagsF2` (6 classes).
   - `Seven.K5Forced3.k5_forced3_cases`: any least-support 7-player optimum beating `v₇` either has `≥ 12` live dice with no leaves and terminal signed pairs, or has `11` live dice in `DenseFive.Critical p t ten tenTagsF2`.
   - `Seven.Residual.k5_forced3_iff` and `Seven.Residual.seven_k5_forced3_iff`: exact two-way equivalence with `IsGreatest (groupPairsValues ((7 - 3) / 2)) (value 7)`.

## Honest Scope & Remaining Open Frontier

This increment is **author-side verified** in a clean empty directory on Lean 4.33.1 / Mathlib v4.33.1 (`-DwarningAsError=true`, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) and published in this repository (no upstream PR submitted or merged; the seven-player exact value conjecture remains open). Two genuinely hard mathematical bottlenecks remain for full closure:

1. **The 6 remaining `f ≤ 2` `K₅` forced-colour classes (`tenTagsF2 = [0, 1, 4, 5, 30, 33]`)**:
   - `f = 2` (`4, 5, 30, 33`): `345,000` local gate tables → `78,120` distinct `Aut(K₅) × Z₂` orbits (`30`: `5,000`; `33`: `4,895`; `4`: `22,955`; `5`: `45,270`).
   - `f = 1` (`1`): `5,400,000` tables (`5 × 60 × 5 × 60 × 60`).
   - `f = 0` (`0`): `777,600,000` tables (`60⁵`), with ~`1.2%` of random orbits attaining `H T / (H + T) ≈ 0.069519` right against the `K₃ + K₂` boundary value (`v₇ ≈ 0.069549`). Closing `f ≤ 1` cannot be done by orbit-by-orbit enumeration and requires a structural/algebraic collapse on the 60-element free-gate bucket.
2. **Dense no-leaf networks on `≥ 12` live dice**:
   - `286` unlabeled narrow no-leaf 7-vertex graphs with `12..21` edges up to `K₇`; vertices reach `freeDeg = 5` or `6` (beyond the `n ≤ 4` catalog), requiring a uniform graph-independent upper bound or projection theorem.

## Independent Replay

See [`verification.txt`](verification.txt) for exact Lean 4.33.1 build metrics, SHA-256 checksums, and `#print axioms` output. To replay all 1,421 modules from source against a pinned upstream shared-dice directory:

```bash
export LEAN_PATH=/path/to/mathlib4/olean/paths
./replay.sh /path/to/pinned/shared-dice-dir
```
