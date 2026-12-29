# A signed pair deletion test for all team sizes

For the [refined odd-player matching pennies problem](https://lefttosolve.com/p/matching-pennies-pairwise-shared-dice), [SignedPair.all_odd_iff](SignedPeel.lean) gives an equivalent obstruction for every odd $n\ge5$. The exclusion of all obstructions remains open.

## A single deletion

Retain a set $S$ and consider two additional players $i,j$. Write $U,V$ for the two unanimity probabilities of $S$, and $H,T$ for the same probabilities after adding $i,j$. The probabilities include independent private randomization. For each underlying roll, let $x,y$ be the two players' probabilities of Heads. Use

$$D=x(1-y)+(1-x)y,\qquad M=(2x-1)+(2y-1).$$

Let $D_+,M_+$ be the expectations of these variables multiplied by the conditional probability of unanimous Heads on $S$, and use $D_-,M_-$ for Tails. These are unnormalized moments. [SignedPair.identity and passes_iff](SignedPair.lean) give

$$4H=2U-2D_++M_+,\qquad 4T=2V-2D_--M_-,$$

$$M_+V-M_-U\le2(D_+V+D_-U)\quad\Longleftrightarrow\quad HV+TU\le UV$$

$$\Longleftrightarrow\quad\exists a\in[0,1],\quad H\le aU,\quad T\le (1-a)V.$$

Thus a common bit shared by $i,j$ can preserve both columns while the other players keep their tables precisely under the displayed test. Zero columns are included. The normalized product satisfies $2^{|S|+2}HT\le2^{|S|}UV$ on every successful deletion. The criterion concerns this particular substitution. Other rewirings may also be possible.

## Iteration and the original measurable model

Apply the test to the current team, updating all moments after each deletion. A terminal team has strict failure on every pair. An empty list of deletions is allowed. [SignedPair.peel](SignedPeel.lean) retains a common bias $a$ for the $k$ detached pairs by a weighted arithmetic mean, with no loss in either column.

For every $n\ge2$ and every real target $c$, [SignedPair.counter_iff](SignedPeel.lean) equates a strictly better original measurable profile with the existence of a monotone Boolean table on the original dice, biases, a terminal team $S$, and $a\in[0,1]$ such that

$$n=|S|+2k,\qquad c<a^k U,\qquad c<(1-a)^k V.$$

Forward, [Pareto.dominate](../seven/src/Pareto.lean) bounds both columns of the original measurable profile by a monotone binary profile. Then the finite iteration applies. Backward, [SignedPair.realize](SignedRealize.lean) adds independent pairs on omitted vertices using the original dice and thresholds them. Survivors can still read their signals to omitted vertices. No assumption about recovery of hidden inputs is used.

## Checks on what information is preserved

The orientation diagnostic was prompted by a protocol entropy experiment inspired by OpenAI's [Protocol definitions](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean) and [Full grid statement](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L33634-L33682). In the four-bit example $(a,a,b,b,c,c,d)$, flipping the second output changes the first pair's disagreement from zero to one and its spin product from one to minus one. This application uses no protocol inequality or extra disclosures.

[SignedExample](SignedExample.lean) also proves that a second pair's test can change. In a legal five-player monotone network the four leaves copy the bits $u,v,c,d$ shared with the central player 3, with respective biases $1/2,1/2,9/10,1/10$. The centre accepts if both $c,d$ are high, or if at least one is high and $u,v$ are both high. With probabilities measured in units of $1/400$,

| Team | Heads | Tails |
|---|---:|---:|
| 12345 | 9 | 9 |
| 345 | 36 | 36 |
| 123 | 91 | 91 |
| 3 | 118 | 282 |

Pairs 12 and 45 initially both pass. After deleting 45 the test for 12 fails since $91/118+91/282>1$. This example is about deletion order and gives no counterexample to the proposed game value.

## Reproduction and credit

Run `lake env bash /absolute/path/to/signed-pairs/replay.sh` in a built Mathlib v4.33.1 checkout on Linux with Lean 4.33.1. The [ten modules](modules) use five shared source files from [seven/src](../seven/src/) at this same commit. See [checks](CheckSigned.lean) and [results](verification.txt).

Liuning Peng with OpenAI Codex assistance in analysis, formalization, testing and drafting. The game is due to Brice, Henzinger and Thejaswini. Pair peeling and common-bias equalization are also used in [MonMothma1ABY's R1](https://github.com/lefttosolve2/open-math-agents/pull/381658). This version tests signed moments on the surviving team, with a separate converse by filling out the original player set. See [original declarations and licensing](../README.md).
