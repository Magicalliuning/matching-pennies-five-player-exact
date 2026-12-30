# Two comparable patterns suffice when one score is increasing

[Ordered.comparable](OrderedPatterns.lean) concerns two arbitrary real scores $F,G$ of a finite family of independent binary inputs with any biases, including 0 and 1. Assume only that $F$ is increasing in the coordinatewise order. There are configurations $y\le x$ and $a\in[0,1]$ such that

$$\mathbb E F\le aF(x)+(1-a)F(y),\qquad
\mathbb E G\le aG(x)+(1-a)G(y).$$

The second score need not be monotone. Unlike the earlier [two-pattern selection](../rewiring/TwoPatterns.lean), the selected configurations are comparable.

## Proof

First center both functions at strictly smaller targets. If no comparable pair clears both targets, a lower pattern $y$ with $F(y)<0<G(y)$ requires a multiplier of at least $G(y)/(-F(y))$. Let $P(x)$ be the maximum of all those requirements for $y\le x$, or zero if there are none. The failure of every comparable trade implies $P(x)F(x)+G(x)\le0$. The price $P$ is nonnegative and increasing. [Harris's correlation inequality](ProductAssoc.lean) gives $\mathbb E(PF)\ge\mathbb E P\,\mathbb E F\ge0$, contradicting $\mathbb E G>0$. Compactness gives weak inequalities at the original targets. Harris's inequality is classical, see [MIT 18.226, section 7.1](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec_full.pdf#page=113). We prove the needed form directly in Lean.

## Consequence for seven players

[Ordered.block](OrderedBlock.lean) replaces any nonempty group of input bits by a common selector while retaining all exterior biases. Each replaced bit is fixed or copies the selector. For two bits this leaves just five branches in [Ordered.pair](OrderedPair.lean). These are either bit fixed at either value, or the two bits equal. The incomparable pair 01 and 10 drops out. The substitutions preserve monotonicity.

[Ordered.Tree](OrderedTree.lean) permits repeated reductions, comparisons in both orders of two biases and a final assignment to legal pairs. The synchronized selector is an intermediate variable. A leaf must separate both positive supports at every required player. A successful certificate returns a legal measurable profile.

[OrderedSeven](OrderedSeven.lean) applies this to a least-support seven-player optimum. After synchronizing any two live dice, no such certificate can cover both projected winning sets on the other coordinates. If a third die determines the winning colour, the same obstruction applies after removing that die and using five-player certificates. This targets the cases with an isolated pair as well as networks with no leaves. The exact value is still open.

## Verification

Use Lean 4.33.1 with Mathlib v4.33.1 on Linux and the [pinned supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice). From Mathlib run

```bash
lake env bash /absolute/path/to/ordered-patterns/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

See [631-module manifest](sources.tsv), [15 axiom checks](verification.txt) and [type checks](CheckOrdered.lean). We checked dependency hashes and built the seven extensions in a fresh directory on compiled dependencies.

Liuning Peng with OpenAI Codex assistance. Uses earlier finite-game results developed with Antigravity assistance. See [credits](../README.md).
