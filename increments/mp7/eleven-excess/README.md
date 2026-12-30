# An eleven-unit edge-end bound for every odd team size

Fix odd $n=|S|+2k\ge5$. Give each player an arbitrary binary-dice response table, possibly randomized. Keep all exterior inputs when evaluating the probabilities $X_S,Y_S$ of unanimity on $S$. Let $E(S)$ count the nondegenerate dice internal to $S$, and let $c$ be the greatest triangle-and-pairs candidate value for $n$.

[OddKernel.eleven_excess](TeamExcess.lean) proves that, for any common pair bias $a$,

$$\min(a^kX_S,(1-a)^kY_S)>c
\quad\Longrightarrow\quad |E(S)|\ge9,\qquad 2|E(S)|\ge |S|+11.$$

For the full team a strict improvement needs at least $(n-3)/2+7$ nondegenerate binary dice and at least nine in all cases. The earlier [measurable reduction](../terminal/) supplies a binary witness whenever the conjecture fails. This is a necessary condition, not an upper bound on all strategies with more dice.

## Proof

The previous [edge count](../eight-kernel/) allowed $2|E(S)|=|S|+9$ only if repeated leaf removals left nine players of degree two. We exclude this case.

* [TeamRelabel](TeamRelabel.lean) transports the surviving players and their internal inputs to a smaller game. [TeamChain](TeamChain.lean) and [TeamEmbed](TeamEmbed.lean) implement the [adjacent-chain compression](../adjacent-chain/) in the presence of extra pairs, randomized rows and exterior inputs. The new set of survivors can differ from the original one. It has the same size, strictly fewer internal live dice and both unanimity probabilities at least as high.
* On nine edges any two adjacent degree-two vertices must therefore have a common third neighbour, since [fewer than nine edges cannot suffice](../ten-core/NineFloor.lean). If all nine degrees are two, such a triangle is isolated. Removing the even complement leaves three survivors, which cannot improve the benchmark. See [TeamNine](TeamNine.lean).
* Parity then raises the bound by two edge ends. At equality in the new bound the pruning calculation gives seven vertices with nine edges, nine with ten, or eleven with eleven. The exact value for seven players is open.

## Verification

Use Lean 4.33.1 and Mathlib v4.33.1 on Linux with the [pinned supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice). From Mathlib run

```bash
lake env bash /absolute/path/to/eleven-excess/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

The [manifest](sources.tsv) lists 611 modules. We checked dependency hashes and built six modules in a fresh directory on compiled dependencies with [15 axiom queries](verification.txt). [CheckEleven](CheckEleven.lean) also checks the weighted probabilities directly.

Liuning Peng with OpenAI Codex assistance in the argument, formalization and checking. Includes earlier work with Antigravity assistance on embedding and removing even components. See [credits](../README.md).
