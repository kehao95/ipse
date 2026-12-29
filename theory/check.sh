#!/bin/sh
# Read precompiled Mathlib. Never modify the shared Lake project or reuse local proofs.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd -P)
. "$root/theory/env.sh"
cd "$root/theory"
out=$(mktemp -d /tmp/horos-theory.XXXXXXXX)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out$libs"
# Conditional constructions and their uses first. Then the fixed slices,
# resource bounds, and the end-to-end statements that depend on them.
for m in Discovery History Binding Residual Series \
    Frontier Network Table Greedy Cost Fair Schedule Choices Growth; do
    echo "checking $m"
    lean -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
lean -DwarningAsError=true Audit.lean
