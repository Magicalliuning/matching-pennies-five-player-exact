#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
echo "Staging in $out"
while IFS= read -r mod; do
  cp "$mod.lean" "$out/"
done < modules
cd "$out"
sha256sum --quiet -c "$root/SHA256SUMS"
export LEAN_PATH="$PWD:${LEAN_PATH:?set LEAN_PATH to the built base (397 sibling modules) plus Mathlib v4.33.1 search path}"
lean --version
while IFS= read -r mod; do
  echo "$mod"
  LEAN_NUM_THREADS=1 lean -j1 -M6144 -o "$mod.olean" "$mod.lean"
done < "$root/modules"
echo "REPLAY_OK"
