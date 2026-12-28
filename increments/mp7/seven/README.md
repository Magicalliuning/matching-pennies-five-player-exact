# The seven-player game with pairwise shared dice

For the seven-player specialization of the [refined question](https://lefttosolve.com/p/matching-pennies-pairwise-shared-dice), the exact value is still open. The results below include the full measurable game, with all 21 independent dice and conditionally independent private randomization. The upper bound does not use the external five-player certificates.

## Bounds

Write $H,T$ for the two probabilities of unanimity, and $v_7$ for the supremum of their minimum. For $r$ in the open unit interval satisfying $4r^7=(1-r)^4(1+2r)^3$, put $p=2r^2/(1+r)$. We prove

$$
V=r^3p^2\le v_7\le 3/40,\qquad 128HT\le18/25.
$$

Here $V$ is the maximum over the two construction parameters, with $0.069549009835414900077725332562511<V<0.069549009835414900077725332562512$. [Seven.lean](src/Seven.lean) and [Threshold.lean](src/Threshold.lean) give the scalar identification and interval. [Global72.lean](src/Global72.lean) proves the product bound and the resulting upper bound.

The product argument first dominates both payoffs by those of monotone binary response tables. It compares the probabilities of the events in which a player reports a given sign and a specified subset of incident signals have that sign. Conditioning on the other signals lets a neighbour copy a single bit or play a constant. This gives a family of local Cauchy bounds. The later steps use intersecting events, a change of the comparison probabilities and simultaneous estimates along a two-edge path. See [Local](src/Local.lean), [Overlap](src/Overlap.lean) and [ForkBound](src/ForkBound.lean) for parts of the argument.

## What remains

[Seven.seven_unequal_iff](src/EqualCore.lean) is an equivalence with a residual upper bound. A failure of the conjecture yields a globally optimal monotone binary table with a minimal number of live inputs and the listed structural properties. In particular, a player with exactly two live inputs has adjacent neighbours. The two inputs are forced to the same colour on unanimity of that colour. The neighbours' shared input must be free, the two forced-colour probabilities must differ, and the neighbour on the larger-probability side must have at least four live inputs. The equal-bias case uses [Equal.common](src/EqualResult.lean). It does not assume identical responses by the neighbours.

The remaining inequality includes networks without a degree-two player. Passing a necessary test gives no construction of a counterexample. A true counterexample needs a strategy above $V$. A finite table with such payoffs gives a measurable strategy by thresholds on the original uniform dice.

## Reproduction

Use Lean 4.33.1 and Mathlib v4.33.1 with its dependencies built. From the Mathlib project run `lake env bash /absolute/path/to/seven/replay.sh` on Linux with Python 3 and GNU sha256sum. The script checks the source hashes, uses a new build directory, compiles the 292 modules in [dependency order](modules), runs [CheckA12](src/CheckA12.lean), and checks the axiom output. No precompiled project modules or exploratory programs are required. The [verification summary](verification.txt) is for an author-side rebuild.

Liuning Peng with OpenAI Codex assistance in derivation, formalization, drafting and testing. See [attribution and scope](../README.md). The initial reduction and construction build on this repository's earlier Lean files. For the distinct general pair-removal approach see [MonMothma1ABY's R1](https://github.com/lefttosolve2/open-math-agents/pull/381658) and its [degree-two](https://github.com/lefttosolve2/open-math-agents/pull/382167) and [mandatory-input](https://github.com/lefttosolve2/open-math-agents/pull/382615) branches, including [amp2600's lemma](https://github.com/lefttosolve2/open-math-agents/pull/382670). These files do not import the upstream reduction.
