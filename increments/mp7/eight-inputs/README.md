# Both eight-input graphs on five players

[Profile.eight_inputs](RouteBoth.lean) proves the two inequalities left by the [local projection criterion](../local-projections/). The result covers **every** directedly separated pair of scores on each of the two layouts. It uses neither optimality nor a restriction on the biases.

The layouts are the complete graph on five players with two edges deleted, either incident or disjoint. Order the remaining eight inputs lexicographically, with the labelling in [RowCriterion](../local-projections/RowCriterion.lean). Let $F,G\le1$ be real functions of the eight bits. Assume that for every $x$ with $F(x)>0$ and every $y$ with $G(y)>0$, each player sees some bit that is 1 in $x$ and 0 in $y$.

For arbitrary independent Bernoulli inputs, every nonnegative integer $k$, any $a\in[0,1]$ and $c$ the greatest triangle-and-pairs value with $k+1$ pairs,
$$\min(a^k\mathbb E F,(1-a)^k\mathbb E G)\le c.$$

This is the support inequality. The passage from unrestricted residual strategies to this hypothesis requires the binary reduction and the projection of positive-mass winning inputs. The seven-player exact value remains open.

## Why the coverage is exhaustive

1. If the bound failed then [the projection theorem](../local-projections/RowCriterion.lean) would give one local pair of truth tables from the finite list at each vertex. Shared coordinates have consistent forced-colour labels.
2. [RouteBucket](RouteBucket.lean) verifies that each label belongs to a three-element set and that every possible entry occurs in its assigned bucket. It proves that every consistent choice of five entries belongs to a product of buckets for a labelling.
3. [RouteScan](RouteScan.lean) covers all $3^8=6561$ labellings, empty buckets included. The certificate generator counts 804 products of individual entries on the incident-deletion layout and 3560 on the disjoint-deletion layout. The proof checks the entire range, independently of these reported counts.
4. For each product the certificate supplies a previously bounded board, a permutation of its inputs and a possible exchange of heads and tails. [RouteCheck](RouteCheck.lean) checks the two local inclusions and the visibility of the inputs. [RouteLaw](RouteLaw.lean) transports the expectations, changing the pair bias to $1-a$ if colours are exchanged. No optimality of the selected board is required.
5. [PathComplete](PathComplete.lean) and [MatchingComplete](MatchingComplete.lean) join the intervals for both layouts. The [earlier 266 examples](../cell-pairs/) together with [four additional bounds](../four-corners/) suffice. The original search filters play no role in completeness.

## Reproduction

Use Lean 4.33.1, a built Mathlib v4.33.1 checkout on Linux and the [pinned supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice). Run from Mathlib

```bash
lake env bash /absolute/path/to/eight-inputs/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

The [manifest](sources.tsv) lists 570 modules. The dependency source hashes were checked and 64 extension modules were built in a fresh directory on compiled dependencies. See [70 axiom queries](verification.txt), including each interval and both final bounds. Finite checks use the Lean kernel.

For a separate recomputation of the certificates, run `python3 search/recompute.py` with g++ supporting C++20. It compares 61 generated Lean modules byte for byte. The verifier checks the proposed choices, including fallback indices and all permutations. It does not rely on the generator's correctness.

Liuning Peng with OpenAI Codex assistance in mathematics, generation, formalization and checking. Builds on work with Antigravity assistance on the earlier five-player bounds and catalogue. See [credits](../README.md).
