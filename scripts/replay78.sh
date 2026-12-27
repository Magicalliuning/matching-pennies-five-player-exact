#!/usr/bin/env bash
# Compare the complete output of the 14 exact checks used in Gap78.md.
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
out=$(nice -n 19 mktemp -d ./recheck78.XXXXXXXX)
for name in spoke78b ang79 end80b spoke80 g83e gamma85 gamma87 split89 light sum93 power83 power84 cost82 cost78; do
  check_memory
  (ulimit -t 5 && exec nice -n 19 python3 -OO "$name.py") > "$out/$name.log"
  nice -n 19 cmp "$out/$name.log" "$name.log"
  printf '%s byte-exact\n' "$name"
done
printf '14/14 outputs matched\n'
