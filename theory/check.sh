#!/bin/sh
# Read precompiled Mathlib. Never modify the shared Lake project or reuse local proofs.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd -P)
. "$root/theory/env.sh"
cd "$root/theory"
out=$(mktemp -d /tmp/horos-theory.XXXXXXXX)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out$libs"
for m in $theory_modules; do
    echo "checking $m"
    lean -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
lean -DwarningAsError=true Audit.lean
