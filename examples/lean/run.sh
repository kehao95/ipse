#!/bin/sh
# Extract a proof fragment from an ordinary theorem, solve a second problem
# without importing the donor, and recompile the result without Horos.
set -eu
base=$(cd "${1:?usage: sh examples/lean/run.sh BOOTSTRAP_WORK}" && pwd -P)
src=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$src/../.." && pwd -P)
. "$root/theory/env.sh"
theory=$root/theory/Discovery.lean
work=$(mktemp -d /tmp/horos-lean.XXXXXXXX)
echo "work=$work"
cd "$work"
export HOROS_BIN="$base/bin" HOROS_REPLAY=0
unset HOROS_SNAPSHOT
check() { lean -DElab.async=false -DwarningAsError=true "$@"; }
cp "$src/"*.lean .
# Use named boundaries in this fixture. No compiled Discovery module or
# bootstrap answer enters either environment.
{
    awk '/^theorem Offers.sound / { exit } { print }' "$theory"
    awk '/^def Covered /,/^$/' "$theory"
    printf 'end Discovery\nend Horos\n'
} >Basis.lean
{
    echo 'import Basis'
    awk '/^namespace Discovery$/ { print "namespace Horos.Discovery"; getline; print }' "$theory"
} >Header
{
    cat Header
    awk '/^theorem Offers.mono /,/^$/' "$theory"
    echo 'end Horos.Discovery'
} >Donor.lean
{
    echo 'import Bridge'
    cat Header
    echo 'run_meta do
  for n in [`Horos.Discovery.Offers.mono, `Horos.Discovery.shortcut] do
    if (← Lean.getEnv).contains n then throwError "leaked theorem {n}"'
    awk '/^theorem shortcut /,/ := by$/' "$theory"
    printf '  horos_prove\nend Horos.Discovery\n'
} >Query.lean

export LEAN_PATH="$work$libs"
check -o Basis.olean Basis.lean
check -o Donor.olean Donor.lean
export LEAN_PATH="$work:$base/support$libs"
check Harvest.lean
"$HOROS_BIN/network" donor.horos
for policy in none roots parts; do
    echo "history=$policy"
    mkdir "$policy"
    export HOROS_POLICY="$policy" HOROS_OUT="$work/$policy" HOROS_NET="$work/$policy/network.horos"
    cp donor.horos "$HOROS_NET"
    if [ "$policy" = parts ]; then
        check -o Query.olean Query.lean
        "$HOROS_BIN/network" "$HOROS_NET" | grep ' nonroot_refs=2 '
    else
        if check Query.lean >"$policy/log" 2>&1; then exit 1; fi
        grep -q 'unresolved search' "$policy/log" && test "$(grep -c 'error:' "$policy/log")" -eq 1 || {
            cat "$policy/log" >&2
            exit 1
        }
        echo 'Unresolved as expected.'
    fi
done
check Export.lean
mkdir clean
cp Basis.lean Delivered.lean clean/
(
    cd clean
    export LEAN_PATH="$PWD$libs"
    check -o Basis.olean Basis.lean
    check -o Delivered.olean Delivered.lean
)
cp clean/Delivered.olean .
check Check.lean
