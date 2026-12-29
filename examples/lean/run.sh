#!/bin/sh
# Extract a proof fragment from an ordinary theorem, solve a second problem
# without importing the donor, and recompile the result without Ipse.
set -eu
base=$(cd "${1:?usage: sh examples/lean/run.sh BOOTSTRAP_WORK}" && pwd -P)
src=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$src/../.." && pwd -P)
. "$root/theory/env.sh"
theory=$root/theory/Discovery.lean
work=$(mktemp -d /tmp/ipse-lean.XXXXXXXX)
echo "work=$work"
cd "$work"
export IPSE_BIN="$base/bin" IPSE_REPLAY=0
unset IPSE_SNAPSHOT
check() { lean -DElab.async=false -DwarningAsError=true "$@"; }
cp "$src/"*.lean .
# Use named boundaries in this fixture. No compiled Discovery module or
# bootstrap answer enters either environment.
{
    awk '/^theorem Offers.sound / { exit } { print }' "$theory"
    awk '/^def Covered /,/^$/' "$theory"
    printf 'end Discovery\nend Ipse\n'
} >Basis.lean
{
    echo 'import Basis'
    awk '/^namespace Discovery$/ { print "namespace Ipse.Discovery"; getline; print }' "$theory"
} >Header
{
    cat Header
    awk '/^theorem Offers.mono /,/^$/' "$theory"
    echo 'end Ipse.Discovery'
} >Donor.lean
{
    echo 'import Bridge'
    cat Header
    echo 'run_meta do
  for n in [`Ipse.Discovery.Offers.mono, `Ipse.Discovery.shortcut] do
    if (← Lean.getEnv).contains n then throwError "leaked theorem {n}"'
    awk '/^theorem shortcut /,/ := by$/' "$theory"
    printf '  ipse_prove\nend Ipse.Discovery\n'
} >Query.lean

export LEAN_PATH="$work$libs"
check -o Basis.olean Basis.lean
check -o Donor.olean Donor.lean
export LEAN_PATH="$work:$base/support$libs"
check Harvest.lean
"$IPSE_BIN/network" donor.ipse
for policy in none roots parts; do
    echo "history=$policy"
    mkdir "$policy"
    export IPSE_POLICY="$policy" IPSE_OUT="$work/$policy" IPSE_NET="$work/$policy/network.ipse"
    cp donor.ipse "$IPSE_NET"
    if [ "$policy" = parts ]; then
        check -o Query.olean Query.lean
        "$IPSE_BIN/network" "$IPSE_NET" | grep ' nonroot_refs=2 '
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
