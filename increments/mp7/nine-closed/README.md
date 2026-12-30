# Complete elimination of the five-player nine-edge (`K₅ - e`) branch

This increment completely closes the paired nine-edge (`K₅ - e` plus isolated pair) branch for the seven-player pairwise shared dice game (`matching-pennies-pairwise-shared-dice`, Lean 4.33.1 / Mathlib v4.33.1, standard axioms only).

## Summary of proved results

1. **Full local-table-to-core routing (`NineCourse0000`..`NineCourse0171`, `NineCourseAll`)**:
   Verifies `Seven.DenseFive.all_nine` across all 62 forced-colour signatures of the nine-edge layout (`nineAllowed k = true → Ready nine present9 nineExtra k`), reducing any `K₅ - e` least-support optimum beating the optimized benchmark to the 8 listed exceptions in `nineExtra` (`Seven.DenseFive.omit_one_case`). Combined with [`seven-exceptions`](../seven-exceptions/), only the single tuple `q19258` (`128, 232, 43136, 43136, 43136`) remains.
2. **Exact elimination of `q19258` (`Q19258SWAR.lean`, `Q19258Order.lean`)**:
   - Six single-leaf synchronized-wire certificates (`wire_order`) force the six strict bias inequalities `q 8 < q 1, q 2`, `q 7 < q 0, q 2`, `q 6 < q 0, q 1` at any least-support seven-player optimum realizing `q19258`.
   - Using the `S₃` symmetry of `q19258` (`swap01`, `swap12`) to sort `q 0 ≥ q 1 ≥ q 2`, `Q19258SWAR` proves `H(q) * T(q) ≤ 967 / 50000 = 0.01934` via a 210-leaf degree-2 six-variable Bernstein branch-and-bound tree verified in pure Lean kernel arithmetic using base-3 Kronecker SWAR (`W = 144`-bit lanes, zero `native_decide`).
   - Since `4 * Vlo² > 0.019348 > 967 / 50000`, `q19258_impossible` derives `False`.
3. **Final branch reduction (`NineFinal.lean`, `CheckCourse.lean`)**:
   - `Seven.DenseFive.omit_one_impossible`: rules out the `K₅ - e` + isolated-pair case unconditionally (assuming `¬IsGreatest (groupPairsValues 2) (value 7)`).
   - `Seven.DenseFive.final_cases`: only two structural branches remain for a least-support seven-player optimum beating the benchmark:
     - a **no-leaf** network (`Wire.short p = ∅ ∧ SignedPair.terminal p t Finset.univ`, with `10 ≤ (live p).card`), or
     - an **isolated pair plus complete `K₅`** (`(live p).card = 11 ∧ Critical p t ten tenTags`).
   - `Seven.Residual.seven_course_iff`: exact equivalence with `IsGreatest (groupPairsValues ((7 - 3) / 2)) (value 7)`.

## Honest Scope

This increment closes **all** five-player nine-edge (`K₅ - e` + isolated pair) strategies in Lean 4.33.1, verified author-side (zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`). The seven-player exact value problem itself remains **OPEN** (pending the no-leaf `≥ 10`-edge networks and the `K₅` + isolated-pair 11-edge branch).

## Reproduction

```bash
LEAN_PATH=/path/to/mathlib/lib ./replay.sh /path/to/pinned/shared-dice
```
