# Removing one of four inputs by varying their biases

[Box.eliminate](BoxMove.lean) concerns two real score functions $F,G$ of finitely many independent binary inputs. Choose four different coordinates and a common orientation. Write 1 for the chosen bit value in each coordinate. Fix the exterior inputs arbitrarily. Assume the following on every such section.

* The first score vanishes except at 1111.
* The second score has the same value at all patterns of the form $ij00$ or $00kl$.
* For $ij=10,01$, its values satisfy $G(ij11)+G(ij00)\ge G(ij10)+G(ij01)$.

For every initial bias vector there is a new one with at least one deterministic input, the same expectation of $F$, and at least as high an expectation of $G$. When the initial biases are interior, only the chosen four change. No optimality hypothesis is needed.

The exterior average preserves the displayed conditions. For four interior probabilities $x,y,u,v$ of the chosen bit, compare $(tx,ty,u/t,v/t)$ at the endpoints of its feasible interval. The product is unchanged and the [alternating comparison](../seven/src/Alternating.lean) guarantees at least one endpoint with no loss in the second expectation. [BoxCheck](BoxCheck.lean) verifies the hypotheses for Boolean events and applies the [seven-link bound](../rewiring/) once a bit is fixed.

## Four more bounds on five players

[BoxFour](BoxFour.lean) handles three tuples on $K_5-P_3$ and one on $K_5-2K_2$. We use the edge and gate conventions of the [earlier catalogue](../rewiring/). Entries p0 and m0 are all-AND tables. The other two path entries are p4 and p295. For p295 the chosen orientation is tails.

[BoxAll](BoxAll.lean) proves the 270 entries, including [the preceding 266](../cell-pairs/), are distinct and bounded for all biases and any number of detached pairs. Coverage of every admissible table on these graphs and the seven-player value are separate questions.

## Verification

From a built Mathlib v4.33.1 with Lean 4.33.1 on Linux and the [pinned supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice) run

```bash
lake env bash /absolute/path/to/four-corners/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

The [manifest](sources.tsv) lists 492 modules. We checked dependency hashes, built the five extensions in an empty directory on compiled dependencies and checked [18 axiom reports](verification.txt).

Liuning Peng with OpenAI Codex assistance in mathematics, proof development and checking. Uses earlier work with Antigravity assistance on the five-player edge bound and enumeration. See [credits](../README.md).
