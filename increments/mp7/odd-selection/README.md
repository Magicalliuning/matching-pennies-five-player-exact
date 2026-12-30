# A smaller search space for every odd team size

[OddKernel.all_odd](OddEquiv.lean) is an equivalence for the full [measurable conjecture](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean). The conjecture holds if and only if there are no witnesses described below. Whether the remaining witnesses exist is open.

Fix an odd $n\ge5$ and the greatest candidate value $c$. The data are independent Bernoulli biases $p$, monotone Boolean rows $t$, a set $S$ of survivors, and a common bias $a$ for $k$ detached pairs with $n=|S|+2k$. Write $X_S,Y_S$ for the two unanimity probabilities on $S$. Require

$$F(S,k,a)=\min(a^k X_S,(1-a)^kY_S)>c.$$

All original inputs remain available. The live graph on $S$ uses only nondegenerate dice internal to $S$.

* The graph is connected. Every nonempty independent set has strictly more neighbors than vertices, so the minimum degree is at least two. At least five players remain. The [edge bound](../cycle-seven/) holds, with at least eight edges for five survivors.
* Every signed pair deletion fails. A stronger test applies to **every** proper subset $U$ obtained by removing $2r$ survivors. For every common bias $b$, $F(U,k+r,b)<F(S,k,a)$. For interior $b$, this strict inequality still holds after multiplying the left side by the [explicit gain factor](../quadratic-information/) for $U$ and $k+r$ pairs, computed at the original rows and biases.
* Let $P,Q$ be the full input laws conditioned on the two unanimous events on $S$. For one common $s\in[0,1]$, every bias satisfies $p_e=sP_e(1)+(1-s)Q_e(1)$. If $k>0$, then $s=a$. The proof uses [a divergence budget](OddWeight.lean) that includes $k=0$.

## Why both directions hold

[OddSelector](OddSelector.lean) chooses a representation of the actual optimum with as few survivors as possible. A smaller set that could tie after the common bias update would contradict that minimum. [OddMinimal](OddMinimal.lean) deduces strict expansion from the equality case of Hall's condition and connectedness by removing an even component. In the other direction, the candidate data alone suffice to realize a strict improvement by a measurable strategy. The witness predicate in [OddEquiv](OddEquiv.lean) never invokes the true game value.

## Reproduction

Use Lean 4.33.1, a built Mathlib v4.33.1 checkout on Linux and the [pinned shared-dice supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice). From Mathlib run

```bash
lake env bash /absolute/path/to/odd-selection/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

The [source manifest](sources.tsv) contains 430 modules. We checked dependency source hashes and rebuilt five modules in a fresh directory using compiled dependencies. [CheckSelector](CheckSelector.lean) includes both the original odd-player type and a seven-player specialization. See [15 axiom checks](verification.txt).

Liuning Peng with OpenAI Codex assistance in derivation, formalization and verification. This builds on work with Antigravity assistance, including the [Hall equality and even-component lemmas](https://github.com/Magicalliuning/math-research-supplements/blob/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice/OddConnected.lean). See [original credits](../README.md).
