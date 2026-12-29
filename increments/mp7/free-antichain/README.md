# A single antichain for the all-free branch

[Lean reduction](matching-pennies-pairwise-shared-dice.R1.H3.R1.lean) for [R1.H3](https://lefttosolve.com/p/matching-pennies-pairwise-shared-dice.R1.H3), a step of [MonMothma1ABY's pair-removal reduction](https://github.com/lefttosolve2/open-math-agents/pull/381658). Liuning Peng (@Magicalliuning) with OpenAI Codex assistance. The two new hypotheses are open. This reduces a step, and neither the step nor the original conjecture is claimed solved.

For any odd team size $n=2m+5$, take the upstream finite model and fix the deterministic wires. In the branch under consideration, no active bit is necessary for either unanimous event. A positive local row extends to a global positive configuration by setting every nonincident coordinate to 1. Every other player then sees at most one zero, and has a positive witness even with that coordinate zero. The corresponding conclusion holds for a negative row by reversing colours.

Take $F$ to be the antichain of minimal positive configurations. A player accepts precisely when the observed row dominates the restriction of at least one member of $F$. Each generator uses only active wires and covers every vertex at least twice. The complement of any matching dominates a generator. The projected gates reproduce the two original probabilities $P,Q$ exactly. The proof also transfers Pareto maximality to comparisons with all generating families.

The remaining hypotheses use this representation for the degree-three and minimum-degree-four cases. For a candidate family on two fewer vertices, let $U,V$ be its two positive unanimity probabilities. The inequality $PV+QU\le UV$ allows a detached pair of bias $P/U$. Both original probabilities are then preserved or improved. The two hypotheses are sufficient for the upstream step. We do not claim the reverse implication for all families quantified in the hypotheses.

## Checking

Use Lean 4.33.1 with Mathlib v4.33.1. The import is the [parent R1](https://github.com/lefttosolve2/open-math-agents/blob/f0325034591e86396e9b44ecd37de0d777d0f60a/reductions/matching-pennies-pairwise-shared-dice.R1.lean), Git blob `69557623f8dafdf0133d376860f8283c6142ee8b`. Its statement dependency is blob `8bd5eb84be92ba21c6ce176862dd3f70d96d6717`. The local replay omits the statement's placeholder theorem and expands the type reference in the last R1 theorem to its actual statement. R1.H3 and its implementation dependencies are unchanged. The local parent build emitted linter warnings. The submitted reduction compiled without warnings under both implicit-binder options disabled. [CheckComb](CheckComb.lean) checks its type and queries the parent target, helper lemmas, new hypotheses and final implication. All nine queries returned only propext, Classical.choice and Quot.sound. The upstream static linter passed. Platform verification is separate.

To repeat the check with the parent OMA module built on the Lean search path, copy the reduction into a fresh directory as `Comb.lean` together with `CheckComb.lean`. Set LEAN_PATH to include this directory and the dependencies, then run

```sh
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o Comb.olean Comb.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false CheckComb.lean
```

Reduction SHA-256 is `5206dde689818be7e2515c6f6aaae88548d63cf046db0f78572d4c5c3de42702`.
