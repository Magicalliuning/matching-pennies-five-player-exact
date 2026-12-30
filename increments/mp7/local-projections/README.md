# A common local projection criterion for both eight-edge graphs

[RowCriterion](RowCriterion.lean) proves a two-way reduction for five survivors and eight independent binary inputs. It applies to both $K_5-P_3$ and $K_5-2K_2$. The statement takes two real scores $F,G\le1$. Every positive $F$ input and positive $G$ input must be **directedly separated** at each vertex. That vertex sees a coordinate equal to 1 on the first input and 0 on the second. This holds for opposing wins of monotone Boolean rows.

The target bound is
$$\min(a^k\mathbb E F,(1-a)^k\mathbb E G)\le c,$$
where the input biases, the number $k$ of detached pairs and the common pair bias $a$ are arbitrary, and $c$ is the greatest triangle-and-pairs candidate for $5+2k$ players.

## A finite list at each vertex

For a local word $u$, define two Boolean functions.

* $h(u)=1$ if some positive $F$ input restricts to a word at most $u$.
* $g(u)=0$ if some positive $G$ input restricts to a word at least $u$.

Both functions are increasing and $h\le g$. If the bound fails, each incident input must be the sole directed difference there for some pair of positive inputs. Otherwise the [link change](RowReplace.lean) sends it to another link at its opposite endpoint and the [seven-link theorem](../rewiring/) applies. Consequently each local bit has a setting of the others where $h(1)=1$ and $g(0)=0$.

Each bit carries two labels. The first says it is 1 on every positive $F$ input. The second says it is 0 on every positive $G$ input. The [projection lemma](RowProfile.lean) reads these labels from $h$ and $g$ at either endpoint. They agree across each link.

[RowBook](RowBook.lean) and [RowSelect](RowSelect.lean) give a finite list of pairs of truth tables. Every eligible pair can be replaced by a listed one with the same labels, a larger heads support and a larger tails support. For degrees 2, 3 and 4 the list lengths are 2, 15 and 162. Bit indices are little endian. The two integers store $h$ and $g$, so the second winning set uses the **zeroes** of the second integer.

## Both directions

[Profile.criterion](RowCriterion.lean) shows that the target for all directedly separated scores is equivalent to the same bound for the indicator scores obtained from all choices of local entries with consistent labels. In one direction the selected rows dominate both original positive supports. In the other, [RowLaw](RowLaw.lean) proves directed separation for every listed row. The theorem `recover` produces a measurable strategy in the original game with both weighted probabilities at least the two indicator expectations with their pair factors. A violation therefore gives a genuine counterexample.

The criterion leaves the bounds for consistent combinations to be checked. In particular it does not assume that [the 270 examples](../four-corners/) exhaust them, or settle the exact game value.

## Verification

With Lean 4.33.1, a built Mathlib v4.33.1 checkout on Linux and the [pinned shared-dice supplement](https://github.com/Magicalliuning/math-research-supplements/tree/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/shared-dice), run from Mathlib

```bash
lake env bash /absolute/path/to/local-projections/replay.sh /absolute/path/to/increments/2026-12-30/shared-dice
```

The [manifest](sources.tsv) contains 447 modules. We checked dependency hashes and built nine modules in a fresh directory on compiled dependencies. All [25 axiom queries](verification.txt) use only standard axioms or none.

Liuning Peng with OpenAI Codex assistance in the reduction, formalization and verification. Includes earlier truth-table and edge-bound work with Antigravity assistance. See [credits](../README.md).
