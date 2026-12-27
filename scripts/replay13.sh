#!/usr/bin/env bash
# Run from a directory containing the submitted files. Uses one command at a time.
set -euo pipefail
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
src="$(cd -- "$(dirname -- "$0")" && pwd)"
work="$(nice -n 19 mktemp -d "$src/run13.XXXXXXXX")"
cd "$work"
export TMPDIR="$work"
mode="${1:-structure}"
[[ "$mode" = structure || "$mode" = full ]] || exit 2
job13(){
  local m
  read -r _ m _ < <(nice -n 19 grep '^MemAvailable:' /proc/meminfo)
  (( m >= 12582912 )) || { echo "MemAvailable below 12 GiB" >&2; exit 12; }
  nice -n 19 "$@"
}
job13 python3 "$src/sparsegen.py" 13 5 5 > density13k5.in 2>density13k5.desc
job13 python3 "$src/sparsegen.py" 13 7 > density13k7.in 2>density13k7.desc
job13 python3 "$src/groupgen9.py" density13k5.in >fam9.in 2>fam9.desc
for t in density13k5.in density13k5.desc density13k7.in density13k7.desc fam9.in fam9.desc; do
  job13 cmp "$src/$t" "$t"
done
if [[ "$mode" = full ]]; then
  for c in group9 fastv2; do
    job13 "${CLANG:-clang}" -std=c17 -O3 -Wall -Werror -march="${ARCH:-znver4}" "$src/$c.c" -o "$c"
  done
  job13 ./group9 5000000 8 9 0 30 0 <fam9.in >fam9.log
  job13 ./fastv2 5000000 45 1 31 <density13k7.in >density13k7.v2
  job13 cmp "$src/fam9.log" fam9.log
  job13 cmp "$src/density13k7.v2" density13k7.v2
else
  job13 ln -s "$src/fam9.log" fam9.log
  job13 ln -s "$src/density13k7.v2" density13k7.v2
fi
job13 python3 "$src/groupaudit.py" fam9.in fam9.log >fam9.audit
job13 python3 "$src/denscheck.py" density13k7 45 5000000 >density13k7.audit
for t in fam9.audit density13k7.audit; do
  job13 cmp "$src/$t" "$t"
  job13 cat "$t"
done
echo "D=13 $mode complete"
