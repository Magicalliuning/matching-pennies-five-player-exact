# Eliminating strategies and biases by a finite entropy minimax formula

[Information.formula](InformationGame.lean) proves the following equality for the original measurable pairwise dice game, including independent private randomization, for every $n\ge2$. The argument formalizes the binary version of [our earlier entropy minimax note](https://github.com/Magicalliuning/matching-pennies-five-player-exact/blob/93095489d611d3035f778dda88406e0733a46b1c/docs/EntropyMinimax.md). All logarithms are natural.

Let $P,Q$ be probability laws on binary configurations of the $\binom n2$ dice. They can have dependencies. For every $x$ of positive $P$-mass and every $y$ of positive $Q$-mass, require the edges with $x_e=1$ and $y_e=0$ to cover all players. Write $P_e,Q_e$ for the one-edge marginals. Define

$$\Phi(s)=\sum_e H(sP_e+(1-s)Q_e)-sH(P)-(1-s)H(Q).$$

Then

$$-\log v_n=\min_{P,Q\text{ satisfying the cover condition}}\max_{0\le s\le1}\Phi(s).$$

Both extrema are attained. The parameter $s$ belongs to the comparison of the two laws. It is not a new move in the game. The exact upper bound in the refined odd-player problem is equivalent to the lower bound on this maximum for every such pair of laws, as made precise in `Information.odd_iff`. That lower bound at the proposed value is open.

## Both directions

Given an improvement over $c\in(0,1)$, dominate its two columns by a monotone binary profile, then condition the independent input law on Heads unanimity and Tails unanimity. Monotonicity gives the directed cover. The weighted divergence to any common product reference dominating the supports splits into $\Phi(s)$ plus the sum of the marginal divergences. Hence $\Phi(s)<-\log c$ throughout the closed interval.

In reverse, suppose that strict inequality holds throughout. For $0<s<1$, choose as reference the product of the mixture's edge marginals. The two divergences to this reference have weighted mean $\Phi(s)$. Choose a compact subinterval away from the endpoints using the strict margin of the maximum. Either an endpoint works or the divergences agree somewhere inside by continuity. Both are then below $-\log c$. Threshold the independent uniform dice at the chosen biases. Each player reports Heads on the upward closure of the local projection of the positive support. The cover forces Tails throughout the other support. The support-sensitive log inequality in `Information.chance_bound` proves that both resulting probabilities exceed $c$. No logarithm of a missing reference atom is used as a finite divergence contribution.

## What survives deleting a pair

[Information.pair_invariant](InfoCut.lean) considers an edge $e$ which is always 1 under $P$ and always 0 under $Q$. Complement this bit only in $Q$, obtaining $Q'$, and remove the two endpoints from the required cover. For every $s\in[0,1]$, writing $h$ for binary entropy and $S$ for the required player set,

$$\Phi_{P,Q}(s)-|S|h(s)/2=\Phi_{P,Q'}(s)-(|S|-2)h(s)/2.$$

All the other coordinates are still charged, including signals now seen by just one surviving player. The new common bit is constant. [Information.exact_charge](InfoLeak.lean) proves the converse for this relabeling. For interior $s$, the drop in $\Phi$ is at most $h(s)$, with equality precisely when the two edge marginals have disjoint support, in either orientation. Any shared atom makes the inequality strict. The conclusion is about this particular operation. The separate [signed pair test](../signed-pairs/) concerns actual payoff domination.

This comparison was prompted by the recovery and prediction requirements in OpenAI's [Protocol definitions](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean) and [Full grid statement](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L33634-L33682). No protocol entropy theorem is invoked. Only the sign is distinguished locally. No recovery of every input bit from the announced actions is assumed.

## Verification and credit

Use Lean 4.33.1 and Mathlib v4.33.1 on Linux. From a built Mathlib checkout run `lake env bash /absolute/path/to/information/replay.sh`. The [nine modules](modules) include five shared source files in [seven/src](../seven/src/) at the same commit. See [the original-type checks](CheckInfo.lean) and [24 axiom queries](verification.txt).

Liuning Peng with OpenAI Codex assistance in derivation, formalization, testing and drafting. See [upstream game, statement and licensing credits](../README.md).
