#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
out=$(mktemp -d)
echo "Staging in $out"
while IFS= read -r mod; do
  file="$mod.lean"
  for pkg in ../seven/src ../signed-pairs ../information ../weighted-information; do
    if [[ ! -e "$file" && -f "$pkg/$mod.lean" ]]; then file="$pkg/$mod.lean"; fi
  done
  cp "$file" "$out/"
done < modules
cd "$out"
sha256sum --quiet -c "$root/SHA256SUMS"
export LEAN_PATH="$PWD:${LEAN_PATH:?set the absolute Mathlib search path}"
lean --version
while IFS= read -r mod; do
  echo "$mod"
  lean -j1 -M6144 -o "$mod.olean" "$mod.lean"
done < "$root/modules"
