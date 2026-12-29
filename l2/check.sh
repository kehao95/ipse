#!/bin/sh
# Only the mathematical law and its executable presentation. No bootstrap.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd -P)
. "$root/theory/env.sh"
work=$(mktemp -d /tmp/ipse-layers.XXXXXXXX)
echo "work=$work"
export LEAN_PATH="$work$libs"
for m in Discovery Local Frontier Generation Coverage Calculus ProofSpace FiniteLayers; do
    cp "$root/theory/$m.lean" "$work/"
done
cp "$root"/l2/*.lean "$work/"
cd "$work"
for m in Discovery Local Frontier Generation Coverage Calculus ProofSpace FiniteLayers Closure Layers Grammar StrictTests; do
    echo "checking $m"
    lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
