# Pairwise shared dice

Research by Liuning Peng (@Magicalliuning) with OpenAI Codex assistance in analysis, proof development, drafting and verification. The original game is due to [Brice, Henzinger and Thejaswini](https://arxiv.org/abs/2601.18303). [Wang's counterexample](https://doi.org/10.5281/zenodo.25133650) concerns the earlier formula with fair pairs. Here both biases are optimized, as proposed by @cole-dav in the [refined question](https://lefttosolve.com/p/matching-pennies-pairwise-shared-dice).

* [Elimination of the ten-edge no-leaf graph and lower bound `11 ≤ (live p).card`](eleven-core/) uniquely classifies the sole surviving 10-edge no-leaf graph (`2223344`), reduces all valid winning tables via forced colours and free core gates to 18 combinations, verifies all 18 by 7-player wire/merge certificates (`TenShape`, `TenSevenMask`, `TenNoLeaf`, `ElevenCore`), and combines with `nine-closed` to prove `11 ≤ (live p).card`, leaving only no-leaf networks with `≥ 11` live dice and isolated pair + complete `K₅` (11 edges).
* [Complete elimination of the paired nine-edge (`K₅ - e`) branch](nine-closed/) completes all 172 routing chunks (`NineCourse0000`–`NineCourse0171`, `NineCourseAll`) across the 62 forced-colour signatures and eliminates the final exception `q19258` via six single-leaf wire orderings and a 210-leaf 6D Kronecker SWAR Bernstein certificate (`Q19258SWAR`, `Q19258Order`, `NineFinal`), leaving only no-leaf networks (`≥ 10` edges) and isolated pair + complete `K₅` (11 edges).
* [Sparse five-player witnesses and five-cycle elimination](sparse-five-cycle/) rules out `≤ 3`-player witnesses and `K₃ + m' K₂` for all odd `n ≥ 5`, peels leaves, eliminates induced `C₅` for all odd `n = 5 + 2k ≥ 5`, pushes any 5-player witness beating the benchmark to `HallFree ∧ min deg ≥ 2 ∧ |liveIn| ≥ 6` (leaving only Bowtie and `C₅ + chord` at 6 edges), and tightens the 7-player `5+2` optimal window to `7 ≤ |live p| ≤ 11` and `6 ≤ |shared d u| ≤ 10`.
* [Bias-order comparisons](shift-test/) certify 101 further five-player gate tuples. The updated list records each comparison.
* [Reassignment and compression](rewiring/) certify 54 explicit tables across both eight-edge five-player graphs, including the seven below.
* [Four disjoint input groups](bundle-test/) exclude seven explicit gate tuples across both eight-edge five-player graphs, uniformly in the number of detached pairs.
* [Minimal survivors](odd-selection/) reduce the full odd-player conjecture to connected, strictly expanding sets with a common conditional weight and strict bounds on every smaller odd subset.
* [All odd team sizes](cycle-seven/) require at least (n−3)/2+6 live edges in any improving binary strategy. The proof also gives the two possible residual sizes at equality.
* [Nine live dice](nine-core/) are necessary for a least-support seven-player optimizer beating the optimized benchmark. Equality requires an isolated pair and a five-vertex graph missing exactly two edges.
* [One bias update for any number of detached pairs](quadratic-information/) gives an explicit exponential gain and an algebraic one-pair test.
* [Weighted entropy](weighted-information/) characterizes the threshold for a specified survivor set and detached pairs.
* [Finite entropy formula](information/) characterizes the original measurable value for every team size and identifies the exact cost of erasing a sign-decoding edge.
* [Directed pairs and triples](odd-packing/) extends the graph classification to arbitrary finite odd sets.
* [Signed pair deletion for all team sizes](signed-pairs/) gives a two-way reduction from the measurable game and shows why deletion tests must be recomputed.
* [Unrestricted seven-player upper bound](seven/#the-half-bound-for-the-squared-normalized-product) gives (128 HT)² ≤ 1/2 and v₇ < 0.0743254447.
* [Previous product bound](seven/#unconditional-product-bound-of-5780) gives 128 HT ≤ 57/80 and v₇ < 0.074609.
* [Earlier seven-player upper bound](upper-715/) gives 128 HT ≤ 143/200 and v₇ < 0.0747392.
* [Previous seven-player upper bound](upper-1439/) proves 128 HT ≤ 1439/2000 and v₇ < 0.074974 for the full measurable game.
* [Three biased inputs](middle-third/) proves a normalized product bound of 0.615 for a majority vertex in the middle third, for arbitrary team size.
* [The all-free branch for arbitrary odd sizes](free-antichain/) reduces the pair-removal step R1.H3 to two claims about antichains.
* [Seven players](seven/) proves 128 HT ≤ 18/25, hence v₇ ≤ 3/40, and gives a structural reduction of the remaining upper bound. A [necessary separation of the two odds](seven/#separation-of-the-two-odds) applies to the remaining degree-two vertices. The exact value remains open.
* [The proposed R2.H1 lower bound](r2h1/) includes a standalone Lean proof for every odd team size at least five.

The [original Lean declarations](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean) are credited to @cenyejinxi. The source blob is `8bd5eb84be92ba21c6ce176862dd3f70d96d6717`. We use narrower imports and omit the open theorem. The declarations from the namespace through `groupPairsValues` agree with that source. The upstream portions retain their [Apache 2.0 license](upstream/LICENSE) and [notice](upstream/NOTICE).
