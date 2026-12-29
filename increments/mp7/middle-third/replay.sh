#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
out=$(mktemp -d)
cp *.lean "$out/"
cd "$out"
export LEAN_PATH="$PWD:${LEAN_PATH:?absolute search path for the R1 module and Mathlib required}"
lean --version
for module in Prices Universal StarCost AllSizes CheckUniversal; do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$module.olean" "$module.lean"
done
