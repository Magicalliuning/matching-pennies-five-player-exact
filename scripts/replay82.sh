#!/usr/bin/env bash
# Compare the complete output of all six integer/rational checks used in Gap82.md.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
check_memory() {
  local key k unit
  while read -r key k unit; do
    if [[ "$key" == MemAvailable: ]]; then
      [[ "$unit" == kB ]] && (( k >= 12582912 )) && return 0
      break
    fi
  done </proc/meminfo
  echo 'Need at least 12 GiB available' >&2
  return 12
}
check_memory
out=$(nice -n 19 mktemp -d ./recheck82.XXXXXXXX)
for name in g83e heavy power83 end82 weak90 cost82; do
  check_memory
  nice -n 19 python3 -OO "$name.py" > "$out/$name.log"
  nice -n 19 cmp "$out/$name.log" "$name.log"
  printf '%s byte-exact\n' "$name"
done
printf '6/6 outputs matched\n'
