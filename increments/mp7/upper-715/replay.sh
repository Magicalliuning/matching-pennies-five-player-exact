#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
out=$(mktemp -d)
echo "New build directory $out"
while IFS= read -r m; do
  path="../seven/src/$m.lean"
  if test -f "changed/$m.lean"; then path="changed/$m.lean"; fi
  cp "$path" "$out/$m.lean"
done < modules
cp changed/CheckTight.lean "$out/"
cd "$out"
sha256sum --quiet -c "$root/SHA256SUMS"
export LEAN_PATH="$PWD:${LEAN_PATH:?absolute Mathlib search path required}"
lean --version
while IFS= read -r m; do
  echo "$m"
  lean -j1 -M6144 -o "$m.olean" "$m.lean"
done < "$root/modules"
lean -j1 -M6144 -o CheckTight.olean CheckTight.lean
