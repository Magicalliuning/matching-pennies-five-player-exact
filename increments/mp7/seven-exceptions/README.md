# Seven of the eight remaining listed nine-edge tuples

[SevenExceptions](SevenExceptions.lean) proves the required upper bound for entries 213, 214, 230, 231, 2065, 6756 and 24142 of the [nine-edge search list](../nine-list/candidates.csv). For every independent bias vector and any detached-pair bias, each score is tested against the optimized triangle-and-two-pairs candidate. The result bounds the **minimum** of the two weighted columns. These seven bounds do not require optimality of the original table.

[MaskSparse](MaskSparse.lean) and [MaskValue](MaskValue.lean) strengthen the earlier certificate rule. Every leaf uses at most eight inputs. A local assignment thus gives a legal five-player table with at most eight live edges. The [previous five-survivor bound](../ten-core/EightFive.lean) applies. At the first split we compare two biases, with a certificate for both possible orders.

[OrbitPay](OrbitPay.lean) transfers such a bound back to the original seven-player data even with a permutation and colour changes. [LastNine](LastNine.lean) proves that **if** a least-support optimum beating the candidate is covered by one of the eight exceptions, then it must be covered by entry 19258. The extra coverage hypothesis still needs separate verification.

## The remaining row

With 01 omitted, position order 02, 03, 04, 12, 13, 14, 23, 24, 34, the remaining tuple has gate codes 128, 232, 43136, 43136 and 43136. Vertex 0 uses AND on its three inputs. Vertex 1 takes a majority on its three inputs. Each of vertices 2, 3 and 4 requires a high bit from 0 and a majority among its other three bits. Both masks at a vertex encode the same Boolean function. In particular, this tuple is a covering strategy still to investigate. It is not a counterexample.

## Reproduction

Use Lean 4.33.1 and Mathlib v4.33.1 on Linux with the [pinned supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice). From Mathlib run

```bash
lake env bash /absolute/path/to/seven-exceptions/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

The [manifest](sources.tsv) lists 695 modules. We checked dependency hashes and built six extensions on compiled dependencies in a fresh directory. See [18 axiom checks](verification.txt) and [type checks](CheckLast.lean).

Liuning Peng with OpenAI Codex assistance in the mathematics, search, formalization and verification. Uses earlier work with Antigravity assistance. See [credits](../README.md).
