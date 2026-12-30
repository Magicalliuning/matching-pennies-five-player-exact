# Elimination of the ten-edge no-leaf graph and lower bound `11 ≤ (live p).card`

This increment closes the unique surviving ten-edge no-leaf graph for the seven-player pairwise shared dice game (`matching-pennies-pairwise-shared-dice`, Lean 4.33.1 / Mathlib v4.33.1, standard axioms only). Combined with [`nine-closed`](../nine-closed/) (which ruled out the paired `K₅ - e` branch), **no seven-player strategy on `≤ 10` live dice can beat the optimized benchmark `v₇`**.

## Summary of proved results

1. **Graph uniqueness (`TenTips.lean`, `TenCapacity.lean`, `TenHubs.lean`, `TenShape.lean`)**:
   Any ten-edge no-leaf least-support seven-player optimum beating `v₇` must have degree sequence `(2, 2, 2, 3, 3, 4, 4)` and is uniquely isomorphic (`TenShape.unique_frame`) to the graph with edges `(0,5), (0,6), (1,3), (1,6), (2,4), (2,5), (3,4), (3,6), (4,5), (5,6)`.
2. **Forced colours and free core gates (`FreeMask.lean`, `FreeTable.lean`, `FreeOptions.lean`)**:
   Separates globally forced inputs from free inputs at each vertex, showing via `remaining_tip`, `HardTips` (`Opposition.third`), `Decodes.isolated`, and `FreeOptions.selected` that all 6 tip edges are forced in pairs `(a, a, b, b, c, c)` while all 4 internal edges `(3,4), (3,6), (4,5), (5,6)` are free, collapsing all valid winning tables to 18 combinations.
3. **Seven-player wire/merge certificates (`TenSevenMask.lean`, `TenNoLeaf.lean`)**:
   Verifies all 18 cases in pure Lean kernel arithmetic (16 single-leaf 7-player wire certificates and 2 depth-1 merge certificates), deriving `TenGraph.ten_noleaf_impossible : False`.
4. **Eleven-edge lower bound and residual classification (`ElevenCore.lean`, `CheckEleven.lean`)**:
   - `Seven.Eleven.eleven_live`: `11 ≤ (live p).card`.
   - `Seven.Eleven.eleven_cases`: only two structural branches remain for a least-support seven-player optimum beating `v₇`:
     - a **no-leaf network with `≥ 11` live dice** (`11 ≤ (live p).card ∧ Wire.short p = ∅ ∧ SignedPair.terminal p t Finset.univ`), or
     - an **isolated pair plus complete `K₅`** (`(live p).card = 11 ∧ DenseFive.Critical p t ten DenseFive.tenTags`).
   - `Seven.Residual.seven_eleven_iff`: exact two-way equivalence with `IsGreatest (groupPairsValues ((7 - 3) / 2)) (value 7)`.

## Honest Scope & Remaining Open Bottlenecks

This increment closes all `≤ 10`-edge seven-player strategies (author-side verified in Lean 4.33.1, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only). The exact seven-player value problem remains **OPEN** on two fronts:
- **Isolated pair + complete `K₅` (11 edges)**: structured and tractable (only 5 of 9,723 `atlas10` tuples survive depth-2 sparse recursive certificates; full routing of `tenTags`'s 30 signatures into `atlas10` and elimination of those 5 exceptions remains to be formalized).
- **No-leaf dense networks (`11 ≤ m ≤ 21` edges)**: 261 non-isomorphic graphs survive current tip/cut conditions (`m = 11`: 22 graphs including 4 tip-free `3333334`; `m = 12..21`: 239 graphs including 146 tip-free up to `K₇`). Without tips, local monotone function spaces explode (`pool 4 = 114`, `pool 5 = 6,894`, `pool 6 = 7,828,354`), and no uniform analytic/entropy upper bound is currently known to close the gap between `128 H T ≤ 1/√2` (`v₇ ≤ 0.074325`) and the exact benchmark (`v₇ ≈ 0.069549`).

## Reproduction

```bash
LEAN_PATH=/path/to/mathlib/lib ./replay.sh /path/to/pinned/shared-dice
```
