#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
supplement=${1:?pass an absolute path to the pinned shared-dice directory}
out=$(mktemp -d)
echo "Staging in $out"
while IFS=$'\t' read -r mod dir; do
  if [[ "$dir" == SUPPLEMENT ]]; then dir="$supplement"; fi
  cp "$dir/$mod.lean" "$out/"
done <sources.tsv
cd "$out"
sha256sum --quiet -c "$root/SHA256SUMS"
export LEAN_PATH="$PWD:${LEAN_PATH:?set the absolute Mathlib search path}"
export LEAN_NUM_THREADS=1
lean --version
while IFS= read -r mod; do
  echo "$mod"
  lean -j1 -M7140 -s32768 -o "$mod.olean" "$mod.lean"
done < "$root/modules"
lean -j1 -M7140 "$root/audit.lean"
