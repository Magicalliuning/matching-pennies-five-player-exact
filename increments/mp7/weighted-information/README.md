# Entropy after removing any number of pairs

[Information.weighted_iff](InfoWeightedIff.lean) connects the [unweighted formula](../information/) to [pair deletion](../signed-pairs/). Take a fixed surviving set $S$ in the original $n$-player network. All dice are retained, including signals now seen by just one surviving player. Write $k$ for the number of detached pairs. For a target $0<c<1$, the following conditions are equivalent.

* There are monotone Boolean tables on the original input sets and independent binary biases such that the unanimity probabilities $X,Y$ of the survivors satisfy $c<r^k X$ and $c<(1-r)^kY$ for some $0<r<1$.
* There are laws $P,Q$ on the full binary input space with the directed cover condition on $S$. For every $s\in[0,1]$,

$$\Phi_{P,Q}(s)+k h(s)<-\log c,$$

where $h$ is binary entropy in nats. The two laws need not be product measures. [InfoWeight](InfoWeight.lean) constructs actual independent biases by mixing their single-edge marginals. The mixture weight also serves as the common bias of the detached pairs. When $n=|S|+2k$, [return_profile](InfoWeightedIff.lean) fills those pairs and produces a legal measurable improvement. For seven players this covers the five survivors with one pair and three survivors with two pairs, among other cases.

## A necessary inequality using all the marginal shifts

For a fixed monotone binary table and input law with biases $p_e$, assume $X,Y>0$. Now take $P,Q$ to be the laws of all inputs conditioned on the respective unanimity events of $S$. Define $B_s$ to be Bernoulli with parameter $s$. For $k=1$ there exists a single $s\in[0,1]$ such that

$$D(B_s\Vert B_{Y/(X+Y)}) + \sum_e D(sP_e+(1-s)Q_e\Vert B_{p_e})
\le \log v_n-\log\frac{XY}{X+Y}.$$

[Information.pair_budget](InfoRebate.lean) retains every marginal divergence. The plain pair substitution only bounds $XY/(X+Y)$ by $v_n$. The common $s$ constrains how much the edge biases may move, including on edges leading to detached players. The general $k$ formula is `Information.budget`. These constraints leave the exact odd-player bound open.

## Reproduce

Run `lake env bash /absolute/path/to/weighted-information/replay.sh` from a built Mathlib v4.33.1 checkout on Linux with Lean 4.33.1. The 14 [modules](modules) include shared files from the sibling seven/src, signed-pairs and information directories at this commit. See [type checks](CheckRebate.lean) and [13 axiom queries](verification.txt).

Liuning Peng with OpenAI Codex assistance in derivation, formalization, testing and drafting. See the [earlier entropy argument](../../../docs/EntropyMinimax.md) and [credits](../README.md).
