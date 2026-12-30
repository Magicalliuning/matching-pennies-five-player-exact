#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
out=$(mktemp -d)
echo "Staging in $out"
mkdir "$out/OMAReductions" "$out/OMAStatements"
oma=${1:?pass the pinned upstream open-math-agents checkout}
stmt="$oma/statements/matching-pennies-pairwise-shared-dice.lean"
red="$oma/reductions/matching-pennies-pairwise-shared-dice.R3.lean"
test "$(git hash-object "$stmt")" = 8bd5eb84be92ba21c6ce176862dd3f70d96d6717
test "$(git hash-object "$red")" = a1b95a7b97cd58f221982c01bc9c620cbafa701c
python3 - "$stmt" "$red" "$out" <<'HERE'
from pathlib import Path
import sys
s,r,o=map(Path,sys.argv[1:])
head,tail=s.read_text().split('theorem main : ')
ty=tail.split(' := by')[0]
assert r.read_text().replace('type_of% @OMA.S_matching_pennies_pairwise_shared_dice.main','('+ty+')')==Path('../terminal/Standalone.lean').read_text()
(o/'OMAStatements/S_matching_pennies_pairwise_shared_dice.lean').write_text(head+'end OMA.S_matching_pennies_pairwise_shared_dice\n')
HERE
cp ../terminal/Standalone.lean "$out/OMAReductions/R_matching_pennies_pairwise_shared_dice_R3.lean"
cp matching-pennies-pairwise-shared-dice.R3.H2.R1.lean "$out/OMAReductions/R_matching_pennies_pairwise_shared_dice_R3_H2_R1.lean"
cp CheckH2.lean "$out/"
cd "$out"
sha256sum --quiet -c "$root/SHA256SUMS"
export LEAN_PATH="$PWD:${LEAN_PATH:?set an absolute Mathlib path}"
export LEAN_NUM_THREADS=1
lean --version
while IFS= read -r m; do
  case "$m" in
    *_H2_R1|CheckH2) opts=(-DautoImplicit=false -DrelaxedAutoImplicit=false) ;;
    *) opts=() ;;
  esac
  lean -j1 "${opts[@]}" -o "$m.olean" "$m.lean"
done < "$root/modules"
