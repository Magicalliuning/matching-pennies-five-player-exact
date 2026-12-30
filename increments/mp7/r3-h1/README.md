# A reduction of R3.H1 on small terminal sets

[The Lean file](matching-pennies-pairwise-shared-dice.R3.H1.R1.lean) proves that three finite-strategy bounds suffice for [R3.H1](https://github.com/lefttosolve2/open-math-agents/blob/0f33da402924bd578cce57674ccdaea0afcdb649/reductions/matching-pennies-pairwise-shared-dice.R3.lean). Here the team has odd size at least five, at most five players remain, and the other players have been replaced by pairs with one common bias. The remaining players retain their full input sets. The parent requires that no pair of survivors pass the signed deletion test.

The proof eliminates all sizes up to three. On five vertices it excludes a deficient independent set, a vertex of degree at most one and the five-cycle. It leaves three bounds for five vertices, at six live internal dice, seven live internal dice, and eight or more. The last hypothesis also keeps the failed pair tests. These hypotheses are explicitly exposed in the file. Separate results for the first two are available in the [shared-dice supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice). The remaining dense five-player case is open.

## Reproduction

Use a built Mathlib v4.33.1 checkout with Lean 4.33.1 and a separate [upstream checkout](https://github.com/lefttosolve2/open-math-agents/tree/0f33da402924bd578cce57674ccdaea0afcdb649). From Mathlib run

```bash
lake env bash /absolute/path/to/r3-h1/replay.sh /absolute/path/to/open-math-agents
```

The script checks both upstream blobs. It removes the open declaration from the statement module and checks that [Standalone](../terminal/Standalone.lean) is exactly the upstream R3 with the original goal type written out. It compiles the proposed child with implicit undeclared variables disabled and runs [the audit](CheckH1.lean). See [author-side results](verification.txt). Linter suggestions remain. Publication here does not imply platform acceptance.

Liuning Peng with Antigravity and OpenAI Codex assistance in proof development and checking. The [original credits](../README.md) and [parent reduction](../terminal/) apply.
