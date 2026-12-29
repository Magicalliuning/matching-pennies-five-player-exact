# Three biased inputs in a binary pairwise network

[Universal.product](AllSizes.lean) holds for any number of players in the finite model. The independent pair signals may have different biases. Every player uses a local, monotone Boolean table. If one player reports the majority of three distinct incident signals and their three Heads probabilities lie in $[1/3,2/3]$, then

$$2^n\Pr(\text{all Heads})\Pr(\text{all Tails})\le 615/1000 < 8(278/1000)^2.$$

This is below the threshold in [R1.H3](https://lefttosolve.com/p/matching-pennies-pairwise-shared-dice.R1.H3). No optimality, regularity, connectedness or oddness assumption is used. [Universal.free_star](AllSizes.lean) derives the strict threshold inequality when that player depends only on the three signals and for each one and each bit value there is a configuration on which the player reports the other bit. This last condition holds on a three-input star with both opposite unanimous witnesses on each wire. When applying the result after fixing deterministic coordinates, use the clamped tables.

The proof uses [MonMothma1ABY's R1](https://github.com/lefttosolve2/open-math-agents/pull/381658), including the three-coordinate resampling and star comparison lemmas. The fair-vote case is in that source as `DiceHub.no_fair_vote`. [Prices](Prices.lean) checks 64 polynomial inequalities for the comparison bias $(22p-3)/16$. [Universal](Universal.lean) bounds the product of the two maximal costs. [StarCost](StarCost.lean) implements the pruning and resampling step for unequal probabilities. This extends the [seven-player calculation](../seven/#three-free-incident-signals) and leaves the more general network questions open.

Liuning Peng (@Magicalliuning), with OpenAI Codex assistance in derivation, formalization and testing. No priority claim. The underlying game is by Brice, Henzinger and Thejaswini. See [credits](../README.md).

## Reproduction

Use Lean 4.33.1, Mathlib v4.33.1 and the upstream R1 module on the Lean search path. See [the dependency versions and placeholder-free staging](../free-antichain/README.md#checking). From this directory run `bash replay.sh` in an environment with an absolute LEAN_PATH for the dependencies. The script uses GNU sha256sum. Author-side fresh build on 2026-12-29, UTC+08, of the five modules in [SHA256SUMS](SHA256SUMS) passed without warnings. The eight [axiom queries and type checks](CheckUniversal.lean) used only propext, Classical.choice and Quot.sound. The polynomial certificate alone uses propext.
