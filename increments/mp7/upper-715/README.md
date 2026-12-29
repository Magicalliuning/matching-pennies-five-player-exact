# Seven players with unrestricted measurable strategies

For any seven-player measurable profile with independent private randomness given the 21 uniform dice, write $H,T$ for the two unanimity probabilities. [Seven.measurable_715 and Seven.interval715](changed/Global72.lean) prove

$$128HT\le143/200, \qquad 0.069549009835414900077725332562511<v_7<0.0747392.$$

This improves the [previous 1439/2000 product bound](../upper-1439/). The exact optimum remains open. No restrictions on the measurable profile or numerical search hypotheses enter the two conclusions.

## Proof outline

1. A binary monotone profile simultaneously dominates the two probabilities. Suppose its normalized product $K=128HT$ exceeds $143/200$. Give a direction $i\to j$ to a signal when its bias times the complement times the probability of copying the input at endpoint $i$ exceeds $1/8$.
2. Every player must have a direction. For the disjoint-cylinder estimate, write $x\le y$ for two opposite response masses and $a,b$ for the associated cylinder probabilities. When the product of the two local ratios exceeds $20449/160000$, one must have $a<y$. Otherwise exchanging the colours gives the upper bound $xy(1-y)\le1/8$. For $x\ge3/8$ this controls the gap $a-x$ directly. For smaller $x$ use the stronger lower bound on $b$ from $xy(1-x)>20449/160000$. See [LiftScalar](changed/LiftScalar.lean).
3. With $Z=x(1-x)$ and the unfavourable input probability $q$, the absence of a direction implies $x\le1/8+(1-q)(1-y)$. The polynomial inequality $(Z-1/8)^2\le(x-1/8)Z^2$ gives $Zq\le1/8$. For $q\le2/11$ we also cap the constrained local ratio by $q$. Together these steps amplify the comparison gain by $11/10$. See [LiftPoly](changed/LiftPoly.lean) and [LiftRows](changed/LiftRows.lean).
4. Two disjoint pairs must be present with a directed triple left over. This uses the sharper [pair threshold](changed/WidePoly.lean) and a [22-leaf pricing certificate](changed/PricePoly.lean) for the three-pair alternative. See [FourMoment](changed/FourMoment.lean).
5. Apply the [fourth-moment alternative](../seven/#a-fourth-moment-estimate-for-a-triple-and-two-pairs) to this partition. It yields $K<697/1000$, a contradiction. The real-valued inequalities in the certificate steps are justified by kernel-checked coefficient comparisons.

## Verification

See the [verification results](verification.txt). Use Lean 4.33.1 with Mathlib v4.33.1. Run `lake env bash /absolute/path/to/upper-715/replay.sh` in a Mathlib checkout with dependencies built on Linux. The script stages only the [104 modules](modules) and [the check file](changed/CheckTight.lean) in a new temporary directory. It uses the files in [changed](changed/) and the remaining files from the sibling [seven/src](../seven/src/) at the same commit, then checks their [hashes](SHA256SUMS). Build this variant in isolation because several module names are shared with the earlier bound. The narrower imports in Construction.lean retain the original game declarations. The open statement theorem is omitted.

Liuning Peng with OpenAI Codex assistance. See [source attribution and licensing](../README.md).
