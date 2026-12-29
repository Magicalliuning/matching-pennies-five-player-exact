# The seven-player game with pairwise shared dice

For the seven-player specialization of the [refined question](https://lefttosolve.com/p/matching-pennies-pairwise-shared-dice), the exact value is still open. The results below include the full measurable game, with all 21 independent dice and conditionally independent private randomization. The upper bound does not use the external five-player certificates.

See the [latest product bound](#the-half-bound-for-the-squared-normalized-product) and [residual restrictions](#exact-identification-of-passing-pairs). The results below are cumulative.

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

## Unequal spoke probabilities

[TipTest](src/TipTest.lean) proves `Seven.seven_screened_iff`. The proof keeps the original measurable target on the left of the equivalence. For an ordered degree-two vertex let $x\le y$ be the two probabilities of the forced colour. Given unanimity of the other four players in the opposite colour, let $h,k$ be the two neighbours' high-state trigger probabilities. Let $\tau$ be the ratio of the mean positive payoff to the high-state positive payoff with both spokes pinned. Write $P=xy\tau$ and let $J$ be the opposite column divided by the probability of opposite unanimity of the other four.

In the comparison using only the high-state gates, biases $X,Y,Z$ preserve the first column exactly if $XYZ=P$. The opposite probability after normalization is $1-XY-XZh-YZk+P(h+k)$. For $P<hk$ the best choice is $X=kw$, $Y=hw$, $Z=w$, where $w^3=P/(hk)$. AM–GM proves optimality. [HighTriangle](src/HighTriangle.lean) shows that strict failure of every interior comparison at that product is equivalent to

$$ (1-J+P(h+k))^3 < 27P^2hk. $$

The equivalence requires $0<h,k\le1$, $0<P<hk$ and $J\le1$. The three additional necessary inequalities in `Rebalance.Restrictions` apply also when $P\ge hk$ and follow from [a product-preserving rebalancing](src/Rebalance.lean). These tests leave further cases unresolved. The [type and axiom checks](src/CheckTip.lean) run after the base in the same replay script.

## A harmonic-mean tangent for unequal biases

[Harmonic.band_bound and seven_band_iff](src/HarmonicResult.lean) exclude a further region. Take a globally optimal representative with minimal live support and a degree-two vertex as in `Channel.Live`. Call its forced colour positive. Order the two spoke probabilities $x\le y$. With both spokes positive, denote the two neighbours' response indicators by $F_i,G_i$ when their shared bit is in state $i$, positive for $i=1$. Write $V^+,V^-$ for unanimity of the four outside players, $a_i=E[F_i G_i V^+]$, $h=E[F_1 V^-]/E[V^-]$, $k=E[G_1 V^-]/E[V^-]$.

The following three conditions together imply $v_7\le V$.

* Both $x,y$ lie in $[0.64,0.65]$, with distinct values allowed.
* Both $h,k$ are at least $19/20$.
* $400a_0\le a_1$.

There is no prescribed bias for the neighbours' shared bit. The outside four need not form pairs. The conditions concern a minimal-support optimum of the original game. Finding an arbitrary strategy in this region does not establish the global bound.

The key is the tangent at the harmonic mean $2xy/(x+y)$. Let $s$ satisfy $E[F V^-]/E[V^-]=ys$ and $E[G V^-]/E[V^-]=xs$ with the shared bit averaged, set $q=\sqrt{a_0/a_1}$, and put $A=(x+y-2xy)\tau$. Then

$$ A(h+k)/2+J=1-xy+xy(1-s)(1-\tau)+(y-x)\tau(h-k)/2. $$

The first error is controlled by the low mode. The second has a favourable sign when $h\le k$. In the opposite order a tilted comparison on the second neighbour's inputs compensates for it. [HarmonicCut](src/HarmonicCut.lean) combines the two comparisons, [HarmonicZone](src/HarmonicZone.lean) handles a more general region, and [HarmonicBox](src/HarmonicBox.lean) proves that the stated hypotheses suffice. [CheckBand](src/CheckBand.lean) checks the original seven-player type and queries the axioms.

## Removing both high-state trigger assumptions

[Outer.band_bound and seven_low_iff](src/OuterResult.lean) strengthen the preceding result. In the same minimal-live optimum with a degree-two vertex, ordered spokes forced to a common colour, and a free edge joining their neighbours, **the two interval conditions and $400a_0\le a_1$ suffice**. No hypothesis on $h,k$ is required. In particular, for a strict counterexample the corresponding optimal representative must satisfy $a_1<400a_0$ whenever both spoke biases lie in the interval.

[OuterData](src/OuterData.lean) bounds the low-state response costs. For $0.665<\tau\le0.730$, [OuterPrice](src/OuterPrice.lean) uses the tilted law and the product of the two payoff bounds. For $0.730<\tau<1$, [OuterWing](src/OuterWing.lean) reallocates the exterior signals to a single centre, then uses a lower bound on the joint trigger mass in the opposite column. Both intervals are excluded. For $\tau\le0.665$ the two high-state trigger estimates follow from the low-state bounds. The [two polynomial tests](src/OuterCert.lean) are checked by the Lean kernel and [OuterLaw](src/OuterLaw.lean) connects them to real inequalities. [CheckOuter](src/CheckOuter.lean) checks the reduction and queries the axioms. The unrestricted low mode and other networks still require proof.

## The full two-spoke box

[BandProof.bound](src/BandResult.lean) removes the low-state mass assumption as well. In a globally optimal representative with minimal live support, let a degree-two vertex have its two incident signals forced to one common colour on unanimity of that colour. Suppose the edge between its neighbours is free. If the two probabilities of the forced colour belong to $[16/25,13/20]$, then $v_7\le V$. They may be unequal. The third bias, both modes of the neighbours' response functions, and the strategies of the other four players are unrestricted within these structural hypotheses.

The earlier small-mass result handles $400a_0\le a_1$. In the other case set $q=\sqrt{a_0/a_1}$, so $q>1/20$. Write $t=(x+y)/2$. The two distinct biases enter the new estimates through the exact inequalities $0\le t^2-xy\le1/40000$ and $|x-y|\le1/100$. In particular [BandShape](src/BandShape.lean) gives separate upper bounds for the arithmetic means of the two high-state and two low-state conditional responses. The bounds account for asymmetry. [BandWings](src/BandWings.lean) gives joint-event bounds and [BandAssembly](src/BandAssembly.lean) transfers the resulting inequalities to the finite optimization problem. The 143 leaves in [BoxBand](src/BoxBand.lean) cover the four parameters $t,s,\tau,q$. Each leaf is checked by the kernel. [BandBudget](src/BandBudget.lean) proves that no permitted leaf can contain a counterexample.

The exact residual statement is [seven_box_iff](src/BandResult.lean), with [type and axiom checks](src/CheckBroad.lean). A strict improvement in the original measurable game would yield a minimal-live optimal table avoiding this entire closed box at every degree-two vertex. Networks with a spoke outside the interval and networks with no degree-two vertex are still under investigation.

## A conditional response bound for arbitrary spoke biases

[Extreme.cap_mean](src/ExtremeResult.lean) applies to any minimal-live optimal table with the degree-two structure `Channel.Live`. Keep both spokes fixed to the forced colour. Average over the free edge between the neighbours. Conditional on the other four players unanimously reporting the opposite colour, the probability that either specified neighbour reports the forced colour is strictly less than $97/100$. This bound applies to each neighbour individually, without the interval restriction in the previous result.

To see the role of deleting two players, write $x,y$ for the two spoke probabilities and $ys,xs$ for the conditional response probabilities. Let $B$ be the four-player probability of opposite unanimity and $B_i$ the corresponding probability with the outside player $i$ omitted. [ExtremeDrop](src/ExtremeDrop.lean) gives

$$ (1-x)B_i\le (1-xys)B. $$

If $ys\ge 97/100$, then $B_i-B\le 3xB/(100(1-x))$. Average the second neighbour's response over the free bit and apply the four-player comparison bound to this function. [ExtremeLaw](src/ExtremeLaw.lean) verifies the scalar inequalities. [ExtremePrice](src/ExtremePrice.lean) transfers them back to the two columns, contradicting the known construction. [CheckTrigger](src/CheckTrigger.lean) checks the updated reduction `seven_light_iff`. Other degree-two cases and higher-degree networks remain.

## Separation of the two odds

[Odds.bound and seven_odds_iff](src/OddsResult.lean) apply throughout the open unit interval. Consider an optimal seven-player monotone binary table with minimal live support. Let a degree-two vertex have two spokes forced to the same colour and a free edge joining its neighbours. If $x\le y$ are the two probabilities of the forced colour and

$$\frac{y}{1-y}\le \frac{26}{25}\frac{x}{1-x},$$

then $v_7\le V$. Thus every such pair of spokes in a minimal-live strict counterexample must satisfy $25(y-x)>x(1-y)$. No lower or upper cutoff on either of $x,y$ is assumed. The earlier square $[0.64,0.65]^2$ also excludes some points outside this odds condition.

The proof uses $t=(x+y)/2$ and retains the product defect $t^2-xy$. Under the displayed hypothesis the defect is at most $1/40000$. [OddsShape](src/OddsShape.lean) bounds the high and low conditional response means separately. [Two kernel-checked trees](src/OddsTree.lean) have 549 leaves for $q>1/20$ and 107 for $q\le1/20$, where $q^2=a_0/a_1$. [OddsBudget](src/OddsBudget.lean) and [OddsReduce](src/OddsReduce.lean) leave a tilted comparison or a central region. [OddsTilt](src/OddsTilt.lean) rules out the former. [OddsCentral](src/OddsCentral.lean) and [OddsNear](src/OddsNear.lean) bring the latter into the harmonic-mean tangent estimate. [OddsGame](src/OddsGame.lean) and [CheckOdds](src/CheckOdds.lean) connect the argument to the seven-player statement.

The further upper bound for more widely separated biases and the case without a degree-two vertex are open. The general odd-player problem remains open as well.

## An explicit residual witness

[Residual.seven_iff_no_witness](src/ResidualWitness.lean) equates the original seven-player equality to the nonexistence of a witness. The predicate [Residual.Network](src/ResidualNet.lean) uses Boolean response tables, real input biases and a real multiplier. Its tests refer to finite input masses and response events. It has no assumption of global optimality and contains no reference to the unknown game value. The auxiliary variables for the triangle tests satisfy explicit mass equations. Real biases remain continuous, so this is not a finite enumeration.

The forward construction in [extract](src/ResidualWitness.lean) passes from a measurable improvement to an optimal table of minimum live support and records necessary conditions. In the other direction [realize and lift](src/ResidualWitness.lean) threshold each incident uniform die at its bias and apply the supplied Boolean response. That measurable profile has both success probabilities exactly equal to the finite head polynomial. Thus strict improvement by such a witness directly refutes the benchmark. A table failing a test need not itself be optimal.

[ResidualGraph](src/ResidualGraph.lean) splits the search into three cases.

1. A degree-two vertex has forced-colour odds separated by a factor strictly greater than $26/25$. Its neighbour on the higher-probability side has at least four live inputs.
2. There is a single isolated pair. Each of the five other players has at least three live inputs, and the full network has at least nine live edges.
3. All seven players have at least three live inputs, hence there are at least eleven live edges.

The split applies to a witness obtained from a strict improvement. None of these three cases has been completely excluded. [CheckResidual](src/CheckResidual.lean) includes the exact type check and axiom queries.

## Four-cycles and counts of forced edges

In a global optimum of minimum live support, a live signal is forced in colour $b$ if every positive-mass unanimous success for $b$ has that signal equal to $b$. There is **no four-cycle forced in the same colour**. In particular each colour forces at most nine live signals. Across the two colours, the number forced in **exactly one** colour is at most ten. A signal forced in both colours is a separate case and must form an isolated pair.

The four-cycle argument formalizes the idea from [Windmill](../../../docs/Windmill.md) and [MixedCore](../../../docs/MixedCore.md) in this repository. The proof uses the success sets and works without a pure AND assumption. In [Alternating](src/Alternating.lean), multiply two opposite probabilities by $t$ and divide the other two by $t$. This preserves the product. The opposite success probability has the form $c+at+b/t$ with $b\ge0$, so at one endpoint of the feasible interval it is at least as high as at $t=1$. The scalar identity does not depend on the number of players. [SquareFaces](src/SquareFaces.lean) and [SquareCorner](src/SquareCorner.lean) justify its hypotheses for the game. The resulting table keeps both probabilities at least as large with strictly fewer live edges.

[SquareCount](src/SquareCount.lean) uses common-neighbour counts and parity at degree three. [SupportCount](src/SupportCount.lean) refines the estimate to $10m\le n^2+7n$ for one such graph with $m$ edges on $n$ nonisolated vertices. For the two graphs of singly forced edges, each graph has a vertex cover outside the support of the other. [ColourCover](src/ColourCover.lean) treats small covers and [ColourCount](src/ColourCount.lean) combines the estimates.

[Residual.seven_no_square_iff](src/SquareResult.lean) adds the four-cycle exclusion and the per-colour bound to the witness test. [CheckSquare](src/CheckSquare.lean) and [CheckColour](src/CheckColour.lean) query the axioms. The combined bound is proved separately for minimal-live optima. These results impose no absolute bound of ten on the total number of live edges, which may include free edges.

## Three free incident signals

[Majority.off_mid](src/MajorityResult.lean) gives a necessary bias restriction at any vertex with exactly three live signals, all free. In a minimal-live optimal table, at least one of the three has Heads probability outside the closed interval $[1/3,2/3]$. The rest of the graph may contain forced signals.

On every supported input, reporting either colour requires at least two of the three signals to have that colour. Otherwise the absence of a forced signal gives an opposite unanimous event with which the local response conflicts. [MajorityCylinder](src/MajorityCylinder.lean) bounds the response mass on each of the eight possible subsets. The comparison probability for a live signal of bias $p$ in this interval is $(22p-3)/16$. [MajorityCert](src/MajorityCert.lean) checks the 64 products of the two local bounds by exact polynomial inequalities. They imply $128HT\le619/1000$, strictly below the known lower bound on the optimal product.

For an all-free residual representative, let $m$ be the number of live signals, and $e$ the number of live signals with bias outside $[1/3,2/3]$. Then $m+e\ge14$. The sum counts an extreme signal twice. [MajorityCount](src/MajorityCount.lean) incorporates both this restriction and the joint count of singly forced signals into `Residual.seven_screen_iff`. [CheckMajority](src/CheckMajority.lean) checks the original type and queries the axioms.

## A fourth-moment estimate for a triple and two pairs

Write $K=128HT$ for the seven-player product in the monotone Boolean model. Split the players into a triple and two pairs. For a block $G$ let $X_G,Y_G$ be its two conditional unanimity probabilities after averaging the inputs internal to $G$. For the triple write $D=64E[X_G^2]E[Y_G^2]$ and $F=8E[X_G]E[Y_G]$.

For each pair assume that in at least one direction the product of the probabilities of reporting Heads with the pair signal high and reporting Tails with the signal low is at least $1/8$. Then [Quartic.alternative](src/QuarticSplit.lean) proves the disjunction

$$K^2\le(161/200)D\quad\text{or}\quad K^4\le F^2 D.$$

Indeed the failure of the first inequality forces both pairs to have $16E[X_G^2]E[Y_G^2]>161/200$ by the two-group inequality. The midpoint comparison, [endpoint certificate](src/QuarticCert.lean) and [chord bound](src/QuarticPair.lean) then give $256E[X_G^4]E[Y_G^4]\le1$ for each pair. The remaining estimate follows from [two Cauchy inequalities](src/QuarticBlock.lean) with the shared-input incidence structure.

Suppose in addition that within the triple there are directions $i\to j\to k$ or $i\to j\leftarrow k$ on distinct players, where a direction means the bias times its complement times the probability of copying that signal exceeds $1/8$. The existing triple estimates give $F\le31/50$ and $D\le301/500$. Thus $K^2\le(161/200)(301/500)$, in particular $K<0.697$. This last bound is conditional on the partition and directions. [CheckQuartic](src/CheckQuartic.lean) checks the conclusions, including the binary strategy realized on the original uniform dice.

## A bound when every player has an outgoing edge

In an admissible monotone binary table, draw $i\to j$ when $i\ne j$ and the bias of their shared bit times its complement times the probability that player $i$ copies this bit exceeds $1/8$. If each of the seven vertices has an outgoing edge, [Packing.directed](src/PackThree.lean) proves

$$ (128 HT)^2 \le (161/200)(301/500) = 0.48461. $$

This gives $128HT<0.697$ under the stated hypothesis. It removes the partition hypothesis in the preceding result for this class of networks. Equivalently, above this squared threshold at least one player has all six impacts at most $1/8$. The conclusion about such a player is on the binary network. There is no outgoing-edge requirement in the separate [unconditional bound](../upper-715/).

Here is the packing argument under the assumption of a strict violation. A triple with an internal directed path or two arrows into one vertex is called a core. Two disjoint cores violate the second-moment estimate. Four arrows entering one vertex violate the star bound. Three disjoint edges would leave one vertex whose arrow extends one of the edges into a core, so the fourth-moment estimate applies.

There must be two disjoint edges. Otherwise take a directed path on three distinct vertices, which exists by parity. Every outside vertex has to point at its middle vertex to meet both edges. With two disjoint edges chosen, the three outside vertices must all point at one endpoint. An arrow between outside vertices gives a third edge, arrows to different edges give two disjoint cores, and arrows to different ends of one edge give three disjoint edges by rematching. The mate of that common target must also send an arrow. Pointing back gives four incoming arrows, pointing at the other pair gives two disjoint cores, and pointing outside gives a third disjoint edge after rematching. See [the first two edges](src/PackLead.lean), [the final case split](src/PackThree.lean) and [the checks on the original probabilities](src/CheckPacking.lean).

## Optimizing a pooled triangle

[Pool.ladder_iff](src/WingPrices.lean) gives an exact test for the following family of deviations. Retain four players and average their two unanimity indicators over their internal dice, obtaining columns $F,G$ on the remaining signals. Route the external inputs of the other three players to one of them, the centre. Give its two spokes equal bias $s$ and the base bias $z$. The two other players use AND on the two signals they see in the triangle. The centre also requires a gate $f$ with values in the unit interval. The routing and binary compression are proved in [PoolMerge](src/PoolMerge.lean) and [Redistribute](src/Redistribute.lean).

Write $A=E[fF]$, $B=E[G]$, $C=E[fG]$. The success probabilities are

$$ s^2 z A,\qquad (1-z(2s-s^2))B-s^2(1-z)C. $$

For a target $v>0$, a strict improvement on both columns is impossible precisely when the following checks all hold.

1. Sort the rolls where $F>0$ by ascending $G/F$. The gate is one below the cutoff, zero above, and a common $d\in[0,1]$ at equality. Set it to zero where $F=0$. Check each ratio occurring in the table and every tie probability. This is the classical randomized Neyman–Pearson argument. [GateThreshold](src/GateThreshold.lean) proves it directly, preserving $A$ and weakly decreasing $C$.
2. Skip $A\le v$ or $B\le v$. For $AC\le vB$ require $(A-v)(B-C)\le vA$. Otherwise require

$$ ((B-v)A+v(B+C))^3\le 27v^2 C A B^2. $$

[WingOptimize](src/WingOptimize.lean) eliminates $s,z$ at the boundary $s^2 z=v/A$. For $AC\le vB$ the best opposite column occurs at $s=1$. In the other case the maximizing choice has $s^3=vB/(AC)$ and $z=sC/B$. If the opposite column strictly exceeds the target there, increasing $z$ slightly improves both columns.

[Pool.improve](src/WingNetwork.lean) shows that a failed test at any positive target implies a strictly better original measurable profile. [Residual.seven_wing_iff](src/WingNetwork.lean) strengthens the counterexample reduction by requiring all four-player subsets in both orientations to pass at the witness's own finite head probability. Every measurable counterexample gives a minimum-support optimal witness satisfying these checks. A witness returns to the original game by thresholding its dice. Passing the tests alone does not establish global optimality. The existence of a residual counterexample remains open. See [type and axiom checks](src/CheckWing.lean).

## Seven tie probabilities suffice at each cutoff

[Pool.finite_all](src/TieNetwork.lean) removes the last continuous gate parameter in the preceding comparison. For fixed columns and target, each cutoff requires at most **seven** candidate values of the common tie probability. The resulting test is equivalent to the inequalities for every randomized gate and every pair of biases in the pooled triangle.

Both $A$ and $C$ are affine functions of the tie probability $d$. For $B>v>0$, put

$$Q=(A-v)(B-C)-vA,\qquad R=((B-v)A+v(B+C))^3-27v^2 C A B^2.$$

Check the preceding prices at $0,1$, at roots of $AC=vB$, and at zeros of the derivatives of $Q$ and $R$, retaining candidates in the unit interval. The respective size bounds are $2+2+1+2$. [TieRoots](src/TieRoots.lean) and [TieCost](src/TieCost.lean) give explicit lists using square roots, with harmless extra candidates allowed. At the switch, $Q\le 0$ implies $R\le 0$. A positive maximum on either closed piece occurs at an endpoint, a switch, or a stationary point. A constant $A$ needs only $d=0$, since $C$ cannot decrease. The degenerate constant derivative of $Q$ cannot yield a missed positive maximum. [TieCheck](src/TieCheck.lean) proves the equivalence including these cases.

[Residual.seven_cut_iff](src/TieNetwork.lean) uses these finite lists on the witness's four-player columns. The underlying network still has unknown real biases. This result removes the continuum of pooled deviations for each fixed network. [CheckTies](src/CheckTies.lean) includes the seven-player statement and the return to measurable profiles after a failed comparison.

## Two-state constraints at a degree-two vertex

[Residual.seven_arm_iff](src/ArmNetwork.lean) retains the finite pooled comparisons and adds two restrictions. A degree-two vertex has two spokes forced to colour $b$, with respective probabilities $x,y$. The neighbours' shared bit is free. Let $V^-$ be the event of unanimity in the opposite colour among the four outside players, $B=\Pr(V^-)$, and $T$ the fourth power of their mean opposite-colour marginal. At each fixed state $c$ of the free bit, write $F_c,G_c$ for the neighbours' Boolean responses when both spokes take colour $b$. Use the unnormalized masses $U_c=E[F_c1_{V^-}]$, $W_c=E[G_c1_{V^-}]$. Bars mean averaging over the free bit. The conditions apply in both player orders.

* [ArmVariance.variance](src/ArmVariance.lean) proves $(U_c-m_c B)^2\le (T-B^2)m_c(1-m_c)$ for $m_c=E F_c$. It applies to any Boolean gate on external inputs. The proof uses two distinct weights on its two level sets. Put $D=T-B^2$ and $f=1-(1-y)^2/(1-xy)$. A joint-gate comparison gives $f\bar W\le\overline{mW}$. Completing the square and applying weighted Cauchy yields the following [two-state estimate](src/ArmAverage.lean).

$$[\max(0,(2Tf-D)\bar W-2B\overline{UW})]^2\le \bar W\,\overline{W(D^2+4DU(B-U))}.$$

* [ArmVariance.loss](src/ArmLoss.lean) gives a separate restriction. Let $H=U_b$, $L=W_{!b}$ and $v_0$ be the rational lower bound in [Threshold](src/Threshold.lean). Then

$$v_0((B-H)\bar W+(H-\bar U)L)\le (1-y)^2 B\bar W.$$

In particular $y\ge 49/50$ forces $H/B>0.994$ and $L<\bar W/5$. The second conclusion uses the earlier $\bar U/B<0.97$ bound. These are restrictions on a minimum-support optimal binary representative. They do not rule out the whole interval $y\ge 49/50$. See [type and axiom checks](src/CheckArm.lean).

## External edges when the spoke product is small

Let the two spokes at a degree-two vertex be forced to colour $b$, with probabilities $x,y$, and let the edge between the neighbours be free. Write $a=xy$ and $v=v_7$. In a minimum-support optimal binary profile, [Clash.pin_floor](src/ClashPin.lean) proves that if $a\le 31/100$, pinning any live edge from either neighbour to an outside player to colour $b$ leaves probability **strictly above** $v/5000$ of unanimity in the opposite colour. In particular, none of these edges can be forced to the opposite colour. Both low-state conditional trigger probabilities are positive by the earlier [zero-trigger lemma](src/OppositeWitness.lean).

Here is the numerical margin. Use the equivalent table from [Switching](src/Switching.lean) and its multiplier $d$ for colour $b$. Write $B$ for opposite unanimity among the four outside players, and $J=v/B$. The two-spoke balance equations give $J=(1-d)(1-as)$ where $s>31/100$. For an external edge $e$, put $N_e=\Pr(\text{opposite unanimity}\mid e=b)$. Dropping its endpoints leaves the degree-two vertex and, after using its two required inputs, a triple whose two unanimity probabilities have product at most $31/400$. [Clash.pin_cost](src/ClashPayment.lean) gives

$$v^2\le (31/400) a d J+(1-d) N_e v.$$

The [scalar bound](src/ClashScalar.lean) gives $adJ\le 39/625$ when $a\le31/100$. The verified construction then forces $N_e>v/5000$. [Residual.seven_pin_iff](src/ClashNetwork.lean) incorporates this restriction in both orientations. A small spoke product with positive low-state triggers remains possible under this test. [Type and axiom checks](src/CheckClash.lean).

## Unconditional product bound of 57/80

[Seven.measurable_57 and Seven.interval57](src/ShiftBound.lean) improve the previous bound for the full game, including the original independent private randomization and all 21 shared inputs.

$$128 HT\le 57/80,\qquad 0.069549009835414900077725332562511 < v_7 < 0.074609.$$

For a vertex with all impacts at most $1/8$, use the cylinder comparison with threshold $3249/25600=(57/80)^2/4$. For the two ratios $L,D$ let $A=(1/8)/(LD)$. In the nontrivial regime $1/8<A\le1$. When the unfavourable input probability $q\le1/4$, the changed probability is at most $4q^2 A$. The inequality $(1-4q)(8A-1)\ge0$ gives the amplification coefficient $8/7$, which works on the larger input probabilities as well. See [ShiftRows](src/ShiftRows.lean), [ShiftScalar](src/ShiftScalar.lean) and [ShiftPoly](src/ShiftPoly.lean).

If every vertex has a larger impact, [Packing.directed](src/PackThree.lean) gives a stronger bound. The three-pair pricing estimate is no longer needed for this argument. Binary domination carries the result to all measurable profiles. See [the 13 axiom queries and explicit types](src/CheckShift.lean). The new modules were rebuilt in a fresh directory on the verified base. The exact value is still open.

## Intervals for the two spoke probabilities

[TipPair.interval](src/TipNetwork.lean) gives the following necessary conditions in the residual degree-two configuration. The two live spokes must be forced to the same colour and the edge joining the neighbours must be free. Write $x,y$ for the probabilities of that colour on the spokes. In a minimum-support optimal representative,

$$x>0.319,\qquad y>0.319,\qquad 0.209<xy<0.821.$$

If $xy\le0.31$, both $x$ and $y$ are strictly below $0.862$. No near-equality assumption on the two biases is needed.

Pair the degree-two vertex with the neighbour on the $x$ spoke by giving them a fair common bit. Pin the other spoke to the forced colour. [TipPair.columns](src/TipPair.lean) shows that, before multiplying by the fair pair probability, the positive column is at least $v_7/(xy)$ and the opposite column is $(1-xs)B$. Here $B$ is the probability of opposite unanimity among the four outside players, and the second neighbour's mean conditional trigger rate is $xs$. Applying the unrestricted $57/80$ product bound to the new seven-player profile gives

$$128v_7^2(1-xs)\le (57/20)xy J,\qquad J=v_7/B=1-xy-(2-x-y)xys.$$

Using $s\le1$, [TipPair.bridge](src/TipInterval.lean) bounds $J/(1-xs)$ by $1-xy+x(1-y)^2/(1-x)$. Both orientations must obey the resulting constraint. [Clash.all_inputs](src/ClashStar.lean) also transfers individual pin bounds to every nonnegative response on a star by positive association. For $xy\le0.31$ the opposite trigger mass at either fixed internal state is at least $(v_7/5000)^4$ times the unconditioned response mean.

[Residual.seven_pair_iff](src/TipNetwork.lean) retains both implications for the original measurable game. [CheckTipPair](src/CheckTipPair.lean) checks the types and axioms. The remaining network cases are open.

## Exact identification of passing pairs

For a seven-player minimum-support optimal monotone binary table, suppose any two nonadjacent vertices have at least three neighbours in their combined live neighbourhood. The latter condition, `Wire.WideCuts`, holds for a strict counterexample after minimum-support optimization. Then the [signed pair test](../signed-pairs/) passes **exactly** on isolated live edges. There is at most one such pair. See [StrictPair.signed_iff](src/StrictPass.lean) and [StrictPair.unique](src/StrictNetwork.lean).

The key issue is that the tested pair need not already have a live common bit. [Sparse.dominate](src/SupportSort.lean) proves simultaneous domination on any prescribed edge cover for any team size. Sort only along those edges, retaining measurability, locality and independence of the ignored coordinates. The cover makes every row pure. Compress the active inputs and use compactness. [SupportBinary](src/SupportBinary.lean) handles constant bits on their actual support.

If a tested endpoint $i$ has live degree at least two, delete all its incident live edges and add the test pair. Every former neighbour of $i$ has another live edge by minimality. The new set still covers everyone and is strictly smaller. Average the surviving five rows over the deleted players' incident signals. Each of these external bits is visible to at most one survivor, so both outside unanimity probabilities are preserved. [StrictPair.strict](src/SupportPair.lean) applies sparse domination to the resulting randomized profile with the two tested players sharing one bit. Passing would contradict minimality. The remaining degree-one cases and the converse for isolated edges follow from the projection and cut conditions.

Consequently a strict counterexample with no isolated pair can be chosen terminal already on all seven players. This does not exclude such terminal networks. [Residual.seven_strict_iff](src/StrictNetwork.lean) adds the exact pair characterization to the original two-way reduction. The [replay script](replay.sh) also uses the three files in the sibling signed-pairs directory listed in [signed.SHA256SUMS](signed.SHA256SUMS). See [type and axiom checks](src/CheckStrict.lean).

## The half bound for the squared normalized product

[Seven.measurable_half, Seven.value_half and Seven.interval_half](src/HalfBound.lean) hold for the full measurable game with independent private randomization. They improve the previous $57/80$ product bound.

$$ (128HT)^2\le 1/2,\qquad 32768 v_7^4\le1,\qquad 0.069549009835414900077725332562511<v_7<0.0743254447. $$

The benchmark remains strictly below this upper bound. If every vertex of the dominating binary network has a direction, [Packing.directed](src/PackThree.lean) already gives $(128HT)^2\le0.48461$. The new argument covers a vertex at which every input has impact at most $1/8$.

Take opposite response masses $x\le y$ in two cylinders with probabilities $a,b$. Let $L=x^2/a$, $D=y^2/b$ and $u=LD$. Only $u>1/8$ needs consideration. The cylinders then depend on disjoint input sets. In particular $x+y\le a+b-ab$. The [scalar bounds](src/HalfSep.lean) give $a<1/2$, $D\le(1-x)^2$ and $u\le a(1-a)^2\le4/27$.

The comparison law keeps the larger column's local bound $D$. To achieve the desired smaller-column bound the other cylinder must grow from $a$ to at least $8ua$. Take its two smallest input probabilities $p\le q$, padding with one probability of one if needed, and write $a=pq(1-r)$. [Half.product](src/HalfProduct.lean) proves the required growth.

* For $a<1/3$ the previous one-input potential suffices at the new threshold. For $a\ge1/3$ the [remaining deficit](src/HalfBase.lean) in relative growth is at most $17/1000$.
* If $r\ge1/40$, each other input of probability $w$ satisfies $a\le w^3$. Thus $8a(1-w)\le27/32$. The [quadratic bound](src/HalfExtra.lean) on its adjusted failure probability supplies a bonus which [sums over the remaining inputs](src/HalfMultiply.lean) to cover the deficit.
* If $r\le1/40$, [Half.two_impact](src/HalfJoint.lean) uses both large failure probabilities simultaneously. Monotonicity implies that the mass for both required signals is at most the impact of the first plus $p$ times the response mass for the second. Consequently $x\le pq(1-y)+(1+p)/8$. For $z=\sqrt{pq}$ this implies $x\le z^2(1-y)+(1+z)/8$. A [seven-leaf polynomial certificate](src/HalfGrid.lean) and [the separation inequality](src/HalfTwo.lean) give $8u\le4-9z/2+5r$. [Half.secant](src/HalfMultiply.lean) controls the two leading factors and the remaining inputs cover the term from $r$.

[Half.tight_lift](src/HalfLift.lean) applies the argument to every cylinder. [CheckHalf](src/CheckHalf.lean) checks the original types and 22 axiom queries. The proof uses no floating-point search assumptions.
