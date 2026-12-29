# One simultaneous bias adjustment for any positive number of pairs

Fix a set $S$ of survivors in a monotone Boolean strategy, with independent binary input biases $p_e$. Retain all inputs, including those incident to only one survivor. Let $X,Y>0$ be the probabilities of unanimous heads and unanimous tails on $S$, and let $P,Q$ be the input laws conditional on those events. Write $P_e,Q_e$ for the conditional probabilities of bit one. For $k\ge 1$ pairs with common bias $r$, define

$$F(p,r)=\min\{r^k X,(1-r)^k Y\},\qquad A_e(r)=r P_e+(1-r)Q_e-p_e,\qquad B_e=P_e-Q_e.$$

The following quantity is nonnegative and is positive whenever at least one $A_e(r)$ is nonzero.

$$G_k(r)=2\left(\sum_e A_e(r)^2-\frac{(\sum_e A_e(r)B_e)^2}{k+\sum_e B_e^2}\right).$$

[Information.improve_table](InfoGain.lean) gives **one** $0<s<1$ and biases $q_e=sP_e+(1-s)Q_e$ with

$$F(q,s)\ \ge\ F(p,r)\exp(G_k(r))\qquad\text{for every }0<r<1.$$

Here $F(q,s)$ uses the same survivor tables, evaluated at $q$. The weight $s$ does not depend on the comparison point $r$. If $n=|S|+2k$, [improve_game](InfoGain.lean) realizes the guarantee with one measurable profile for the [original game](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean). The formal checks include seven players with three survivors and two pairs.

## Derivation

* [balance](InfoBalance.lean) equalizes the two conditional divergences after adding the respective costs of the pairs. The logarithmic costs at the two ends force an interior crossing. The argument does not assume positive mass everywhere.
* [unique_peak](InfoStep.lean) locates a maximizer of the [weighted entropy objective](../weighted-information/) and bounds the drop by at least $2k$ times the squared distance from that point. The balance point yields an achievable payoff via the probabilities of the two conditioning events.
* [Binary Pinsker](InfoPinsker.lean) bounds all edge divergences together with the pair cost. Completing a square eliminates the unknown common weight. No assumption of input recovery from the outputs is used.

## An algebraic test for a single detached pair

When $k=1$, take $r=Y/(X+Y)$ and put $C=1+\sum_e B_e^2$ and $M=C\sum_e A_e^2-(\sum_e A_eB_e)^2$. If $c$ is an upper bound for the game, then

$$2MXY\le C\big(c(X+Y)-XY\big).$$

[Information.pair_slack](InfoQuadratic.lean) proves this at the value. [Information.equality](InfoTest.lean) forces every $A_e=0$ when the ordinary bound $XY=c(X+Y)$ is tight and the test holds. For $0<c<1$ a failure of this algebraic test suffices for a strict improvement by retuning the same tables and appending one pair, as proved in [retune](InfoRetune.lean) and [retune_game](InfoRetune.lean). Passing this test does not certify optimality. The seven-player exact value remains open.

## Verification and attribution

Run `lake env bash /absolute/path/to/quadratic-information/replay.sh` from a built Mathlib v4.33.1 checkout on Linux with Lean 4.33.1. The [21 modules](modules) use sibling directories at this commit. See [28 axiom queries](verification.txt) and [type checks](CheckQuadratic.lean).

Liuning Peng with OpenAI Codex assistance in derivation, formalization, checking and drafting. See the [credits and original problem](../README.md) and [earlier entropy argument](../../../docs/EntropyMinimax.md). The comparison with the [OpenAI protocol](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean) motivated checking which information is retained. No code or theorem from that library is imported.
