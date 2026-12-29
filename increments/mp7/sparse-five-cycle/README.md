# Sparse five-player witnesses, seven-player edge window, and five-cycle elimination

This increment formalizes the end-to-end sparse-network reduction chain on top of [`seven`](../seven/) and [`quadratic-information`](../quadratic-information/) in Lean 4.33.1 + Mathlib (exact match against the 397 transitive base modules in sibling directories, zero `sorry`, zero custom axioms).

The seven-player exact value remains **open**. All theorems here are stage reductions toward the optimal value of the original measurable game.

## Main results

1. **Five-plus-pair strict window for `n = 7`** (`StrictCover`, `StrictEntropy`, `CliqueFive`, `SurvivorCover`, `Orphan`):
   - `dense_price` / `strict_gain`: rules out a `5+2` optimal cover with `≥ 12` live edges on a minimal-live optimal 7-player strategy.
   - `equality_graph` / `equality_laws` / `equality_size`: forces equality on 11 live edges to keep all 10 internal edges of the 5-player survivor set active.
   - `orphan` / `strict_size` / `strict_improved`: handles an isolated survivor inside the 5-player set and strengthens the `5+2` strict edge bound.

2. **Hall-freeness and sparse odd-set classification** (`HallSparse`, `TriMatch`):
   - `hall_floor_sq_le`, `hall_lt_value`, `hall_free_of_ge`: two-sided Finner bound excluding any Hall-violating subset for all odd `n ≥ 5`.
   - `odd_sparse_classify`: for any odd set `S` with `|S| = 2m' + 3`, Hall-freeness forces `|liveIn p S| ≥ m' + 3`, with equality forcing `K₃ + m' K₂` (`TriMatch`).
   - `tri_pareto`, `col_tri_pareto`, `tri_match_le_greatest`: rules out `K₃ + m' K₂` strictly beating `max groupPairsValues ((n-3)/2)` for all odd `n ≥ 5`.
   - `witness_card_ge_five`: eliminates `|S| ≤ 3` witnesses for all odd `n ≥ 5`.
   - `odd_global_edges_ge`: proves `HallFree p univ ∧ (n - 3) / 2 + 4 ≤ (live p).card` for all odd `n ≥ 5`.
   - `seven_counter_edges_ge` and `seven_five_pair_window`: gives `6 ≤ |live p| ≤ 11` and `5 ≤ |shared d u| ≤ 10` in the `5+2` optimal window for `n = 7`.

3. **Leaf peeling and induced 5-cycle elimination** (`LeafPeel`, `CycleFive`):
   - `leaf_pair_bound`, `leaf_peel`: peels a degree-1 vertex together with its unique neighbor, allowing arbitrary crossing edges from the neighbor to the rest of `S`.
   - `five_min_deg_ge_two`: for all odd `n = 5 + 2k ≥ 5`, every 5-player witness beating `max groupPairsValues ((n-3)/2)` satisfies `HallFree`, minimum degree `≥ 2` in `S`, and `5 ≤ |liveIn p S|`.
   - `five_eq_five_is_c5`: any 5-vertex graph with minimum degree `≥ 2` and 5 live edges is an induced 5-cycle `C₅`.
   - `c5_poly_1d_le`, `c5_aaaaa_bound`, `c5_bin_mul_le`, `c5_col_mul_le`: proves `col p t S true * col p t S false ≤ 17/1000` for any induced `C₅` subset `S` in any `n`-player game (with arbitrary private crossing dice).
   - `sharp_const_mem`, `c5_floorPay_lt`: compares against `(2197/8000) * (1/2)^m ∈ groupPairsValues m` (`(2197/8000)² / 4 = 0.01885472265625 > 17/1000`) to eliminate `C₅` with any `k` detached pairs for all odd `n = 5 + 2k ≥ 5`.
   - `five_liveIn_ge_six`: for all odd `n = 5 + 2k ≥ 5`, any 5-player witness beating `max groupPairsValues ((n-3)/2)` is `HallFree`, has minimum degree `≥ 2` in `S`, and satisfies **`6 ≤ |liveIn p S|`** (leaving only Bowtie and `C₅ + chord` at 6 edges).
   - `seven_counter_edges_ge_seven`: every minimal-live optimal 7-player counterexample satisfies `HallFree` and **`7 ≤ |live p|`**.
   - `seven_five_pair_window_six`: tightens the `5+2` optimal window for `n = 7` to `7 ≤ |live p| ≤ 11`, `6 ≤ |shared d u| ≤ 10`, `|live p| ≤ |shared d u| + 1`, `HallFree u d.valᶜ`, and `∀ i ∈ d.valᶜ, 2 ≤ (adjSet u d.valᶜ i).card`.

## Verification

See [modules](modules), [SHA256SUMS](SHA256SUMS), [CheckSparse.lean](CheckSparse.lean), [replay.sh](replay.sh), and [verification.txt](verification.txt).

The 9 new modules plus `CheckSparse.lean` were independently replayed in a clean staging directory on Lean 4.33.1 (`commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) against symlinked `.olean` copies of the 438 pre-existing sibling base modules (covering all 397 transitive base imports, with no `.olean` for any of the 9 new modules or `CheckSparse` present in the search path). All 34 `#print axioms` checks depend solely on `[propext, Classical.choice, Quot.sound]`.

Run `LEAN_PATH=<base_oleans>:<mathlib_v4.33.1_search_path> bash replay.sh` to reproduce.

Attribution: Liuning Peng (@Magicalliuning), with OpenAI Codex assistance on the earlier modules (`StrictCover` through `HallSparse` and initial `TriMatch` draft) and Google Antigravity assistance completing `TriMatch`, `LeafPeel`, `CycleFive`, `CheckSparse`, and the clean replay package.
