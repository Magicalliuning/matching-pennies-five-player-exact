# Two reductions to weighted terminal teams

These versions prove implications with explicit open hypotheses. Neither asserts the exact odd-player value. They are separate Lean modules and should be imported separately.

* [Standalone](Standalone.lean) uses just the game declarations and Mathlib. It proves the measurable-to-Boolean reduction, the optimized lower benchmark and the [signed deletion argument](../signed-pairs/). Each player left on the team keeps the original input set. The two open bounds concern terminal sets of size at most five and at least seven. Both allow any number of removed pairs at a common bias.
* [Terminal](Terminal.lean) uses [MonMothma1ABY's merged R1](https://github.com/lefttosolve2/open-math-agents/pull/381658), including its three-player frontier, rebundling of inputs, product threshold and common-bias comparison. It compresses to a legal network on two fewer vertices after each successful deletion. Here only the five-player and larger terminal bounds remain, both with an arbitrary number of additional pairs. This is a separate research version. It uses a dependency that the main problem's submission format does not allow.

For the second version let $P,Q$ denote the two unanimity probabilities and $U_e,V_e$ the probabilities after dropping the endpoints of $e$. A terminal table satisfies $(U_e-P)(V_e-Q)<PQ$ for every pair, equivalent to failure of the signed test. No preservation of a previous test under deletion is required. The normalized product threshold is $8(278/1000)^2$ in this version.

## Reproduce

Use Linux, Lean 4.33.1, Mathlib v4.33.1, and an [upstream checkout](https://github.com/lefttosolve2/open-math-agents/tree/cca644da71e2998a953caab01ee8ecc875c8bd42) with the statement and R1 source files present. From the built Mathlib checkout, run `lake env bash /absolute/path/to/terminal/replay.sh /absolute/path/to/open-math-agents`. The script checks both upstream Git blob IDs, omits the placeholder statement theorem, and expands the reference to its exact type in R1. The standalone version here already has the explicit type in place of the platform's type macro. No proof depends on the statement theorem.

[CheckStandalone](CheckStandalone.lean) and [CheckTerminal](CheckTerminal.lean) check the exact implication and its axioms. See the [author-side results](verification.txt). The upstream R1 module has linter warnings. Both new modules and both checks compiled without warnings.

Liuning Peng with OpenAI Codex assistance. See [credits for the original game, statement and licensing](../README.md).
