#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
oma=${1:?Supply a checkout of lefttosolve2/open-math-agents}
out=$(mktemp -d)
echo "New build directory $out"
sha256sum --quiet -c SHA256SUMS
mkdir -p "$out/OMAStatements" "$out/OMAReductions"
slug=matching-pennies-pairwise-shared-dice
stmt="$oma/statements/$slug.lean"
red="$oma/reductions/$slug.R1.lean"
test "$(git hash-object "$stmt")" = 8bd5eb84be92ba21c6ce176862dd3f70d96d6717
test "$(git hash-object "$red")" = 69557623f8dafdf0133d376860f8283c6142ee8b
python3 - "$stmt" "$red" "$out" <<'PY'
from pathlib import Path
import sys
s,r,o=map(Path,sys.argv[1:])
statement=s.read_text()
head,tail=statement.split('theorem main : ')
ty=tail.split(' := by')[0]
target='type_of% @OMA.S_matching_pennies_pairwise_shared_dice.main'
assert r.read_text().count(target)==1
(o/'OMAStatements/S_matching_pennies_pairwise_shared_dice.lean').write_text(head+'end OMA.S_matching_pennies_pairwise_shared_dice\n')
(o/'OMAReductions/R_matching_pennies_pairwise_shared_dice_R1.lean').write_text(r.read_text().replace(target,'('+ty+')'))
assert ('theorem main : H1 → H2 → ('+ty+') := by') in Path('Standalone.lean').read_text()
PY
cp "$root"/*.lean "$out/"
cd "$out"
export LEAN_PATH="$PWD:${LEAN_PATH:?Set an absolute Lean and Mathlib search path}"
lean --version
for m in OMAStatements/S_matching_pennies_pairwise_shared_dice Standalone CheckStandalone OMAReductions/R_matching_pennies_pairwise_shared_dice_R1 Terminal CheckTerminal; do
  echo "$m"
  lean -j1 -M12288 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean"
done
