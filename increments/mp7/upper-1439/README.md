# A sharper unconditional seven-player upper bound

For every measurable profile in the seven-player problem, write $H$ and $T$ for the two unanimity probabilities. The full model allows all 21 shared uniform inputs and private randomization. [Global72.lean](changed/Global72.lean) proves

$$
128HT\le 1439/2000,\qquad
0.069549009835414900077725332562511<v_7<0.074974.
$$

The exact value is still open. The product constant decreases from $0.72$ to $0.7195$. The lower endpoint is unchanged.

The proof refines [the previous 18/25 argument](../seven/#bounds). At a single vertex the threshold for a product of cylinder ratios becomes $1439^2/16000000$. The estimate splits an additional interval at $21/50$. The two-player comparison now splits at $9/20$ and $47/100$. For the three-player block the first-moment product bound is $6197/10000$ after normalization. The two directed configurations have second-moment product at most $601/1000$. The path calculation adds rational splits at $5/2,11/4,29/10$. These constants work together because

$$ (6197/10000)(601/1000)<(1439/2000)^3. $$

Use Lean 4.33.1 and Mathlib v4.33.1. In a Mathlib checkout with the dependencies built, run `lake env bash /absolute/path/to/upper-1439/replay.sh` on Linux. The script stages the 99 modules in [order](modules) and a separate [type and axiom check](changed/CheckTight.lean) in an empty directory. It takes the files listed in [changed](changed/) here and the remaining sources from the sibling [seven/src](../seven/src/) at the same commit. These are alternative module versions and should be built in separate directories. The script checks every input against [SHA256SUMS](SHA256SUMS) before compilation.

Liuning Peng with OpenAI Codex assistance. [Model, credit and licensing information](../README.md). The proof uses neither the five-player search certificates nor any unverified numerical optimization.
