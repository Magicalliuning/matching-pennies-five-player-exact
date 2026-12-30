# Reducing R3.H2 on terminal sets of size at least seven

[This Lean reduction](matching-pennies-pairwise-shared-dice.R3.H2.R1.lean) targets [R3.H2](https://github.com/lefttosolve2/open-math-agents/blob/a826774620aeb9d24ce189b70de171e9d83960ad/reductions/matching-pennies-pairwise-shared-dice.R3.lean). The team size is odd, and its survivors retain the original coordinate spaces after pairs are detached.

Every counterexample in the parent has minimum live degree at least two and no Hall violation. With seven survivors the graph must be connected. Independent sets of size at least two have strictly more neighbors than vertices. At seven edges only a cycle can remain, and the transfer to seven binary rows preserves or improves both columns simultaneously.

Four hypotheses suffice for this reduction.

1. A monotone binary table supported on the fixed seven-cycle, with any number of detached pairs. The [companion seven-cycle argument](../cycle-seven/) treats this bound separately.
2. Seven survivors with eight internal live edges, under the degree, connectedness and Hall tests.
3. Seven survivors with at least nine internal live edges under the same tests and the failed pair tests.
4. At least nine survivors with minimum degree two, no Hall violation and the failed pair tests.

The file proves the implication from these hypotheses. It does not prove the full conjecture. The special least-support [nine-edge theorem](../nine-core/) has different quantifiers.

## Reproduction

Use a built Mathlib v4.33.1 checkout with Lean 4.33.1 and a separate [upstream checkout](https://github.com/lefttosolve2/open-math-agents/tree/a826774620aeb9d24ce189b70de171e9d83960ad). From Mathlib run

```bash
lake env bash /absolute/path/to/r3-h2/replay.sh /absolute/path/to/open-math-agents
```

The script checks the upstream statement and reduction hashes. It uses the original declaration type written out for R3, compiles the child reduction with both automatic implicit options disabled, and executes [five axiom queries](CheckH2.lean). See [author-side results](verification.txt). Linter suggestions remain.

Liuning Peng with Antigravity and OpenAI Codex assistance in proof development and checking. See [credits](../README.md) and [parent reduction](../terminal/).
