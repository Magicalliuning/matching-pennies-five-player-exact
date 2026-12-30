# Shortening a chain of two adjacent degree-two vertices

[Chain.path](ChainCompress.lean) is a simultaneous compression theorem for any number of vertices. There is no optimality assumption. It applies to a finite family of independent binary inputs assigned to player pairs and two real scores $F,G\le1$. Require that every positive $F$ input and positive $G$ input differ in the direction 1 versus 0 on at least one bit at each vertex.

Suppose two adjacent players see just the two incident bits on the path $A,U,V,C$, with four distinct vertices. Assume the backup condition of [RowReplace](../local-projections/RowReplace.lean). In a simple graph it suffices that the minimum degree is at least two. Then one can obtain **at least both original expectations** as the two unanimity probabilities on the same players using strictly fewer nondegenerate binary dice than the number of listed inputs. This works even if $A,C$ already share a die.

The [binary specialization](ChainCompress.lean) accepts any monotone Boolean table supported on such a list. When listing exactly the live edges, one saves at least one live edge. The returned table is a legal binary table. The theorem makes no claim that the returned table itself is monotone.

## How the reduction works

An incidence that never supplies the sole directed difference at its vertex permits moving the input to a second link at its opposite endpoint. Otherwise the [degree-two projection lists](ChainType.lean) force the same colour on both central gates. Call that colour 1. Every win in this colour needs all three inputs to be 1. A win in the other colour with middle bit 1 needs both arms to be 0.

Let the arm probabilities be $a,c$ and the middle probability be $b$. Leave a private pair $U,V$ with common die of bias $q=b\max(a,c)$ and use a new shared bit of bias $r=\min(a,c)$ at $A,C$. Then $qr=abc$. For the other winning colour, condition on all exterior inputs.

* If some winning input has the left arm 1 and some winning input has the right arm 1, each outside endpoint can use its own witness. The old conditional score is at most $1-q$.
* Otherwise it is at most the larger of $(1-a)(1-bc)$ and $(1-c)(1-ab)$, equal to $(1-r)(1-q)$. When no winning input exists, the new score can also be zero.

[ChainScalar](ChainScalar.lean) proves the section inequalities, [ChainAvg](ChainAvg.lean) averages over arbitrary exterior inputs and [ChainWire](ChainWire.lean) checks separation for the new assignment. The [repeated-link theorem](../rewiring/) gives legal rows. The distinct-outer-endpoint condition matters because no surviving player should have to use both different witnesses.

## Verification

Use Lean 4.33.1 and Mathlib v4.33.1 on Linux with the [pinned supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice). From Mathlib run

```bash
lake env bash /absolute/path/to/adjacent-chain/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

The [manifest](sources.tsv) has 457 modules. All dependency hashes were checked. Six modules were rebuilt on compiled dependencies in an empty directory with [19 axiom queries](verification.txt).

Liuning Peng with OpenAI Codex assistance. The earlier [seven-player argument](../seven/src/TipAdj.lean) used least support and optimality. Earlier finite-game work includes Antigravity assistance. See [credits](../README.md).
