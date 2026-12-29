#!/bin/sh
# Two serial, unhinted discovery passes. Each pass is replayed in a fresh
# directory without the search program. Set IPSE_PACKAGES as in run.sh.
set -eu
src=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$src/.." && pwd -P)
. "$root/theory/env.sh"
work=$(mktemp -d /tmp/ipse-survey.XXXXXXXX)
echo "work=$work"
unset IPSE_LIVE_MODE IPSE_SNAPSHOT IPSE_REPLAY IPSE_POLICY IPSE_NET
mkdir "$work/support" "$work/theory" "$work/verify"
cp "$root"/theory/*.lean "$work/theory/"
for m in Portable Ledger GenerateProof Bridge Survey; do
    cp "$src/$m.lean" "$work/support/"
done
cp "$src/survey.py" "$work/support/"
driver=$work/support/survey.py

if [ "$#" -eq 0 ]; then
    sh "$root/build.sh" "$work/bin" --search
    cp "$work/bin/ipse" "$work/bin/network" "$work/verify/"
elif [ "$#" -eq 3 ] && [ "$1" = --replay ] && { [ "$2" = none ] || [ "$2" = all ]; }; then
    cp "$3" "$work/snapshot.ipse"
    sh "$root/build.sh" "$work/verify" --network-only
else
    echo 'usage: sh bootstrap/survey.sh [--replay none|all FILE.ipse]' >&2
    exit 1
fi
(
    cd "$work/support"
    for m in Portable Ledger GenerateProof Bridge Survey; do
        LEAN_PATH=. lean -DwarningAsError=true -o "$m.olean" "$m.lean"
    done
)

compile() (
    cd "$1"
    export IPSE_POLICY="$2" IPSE_REPLAY="$3" IPSE_BIN="$work/$4"
    export IPSE_OUT="$PWD/evidence" IPSE_NET="$PWD/evidence/network.ipse"
    export LEAN_PATH="$PWD:$work/support$libs"
    if [ "$IPSE_REPLAY" = 1 ]; then export IPSE_SNAPSHOT="$PWD/expected.ipse"; fi
    for m in $survey_modules; do
        lean -DmaxHeartbeats=1200000 -DElab.async=false -DwarningAsError=true \
            -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { cat "$m.log"; exit 1; }
    done
    # Only load the later modules after all frozen trials, for the full axiom audit.
    for m in $l2_modules ${l3_modules:-}; do
        cp "$work/theory/$m.lean" .
        lean -DwarningAsError=true -o "$m.olean" "$m.lean"
    done
    lean -DwarningAsError=true Audit.lean
    python3 "$driver" collect "$PWD"
    "$IPSE_BIN/network" survey.ipse
)

replay() (
    "$work/verify/network" "$2"
    dir=$work/replay-$1
    python3 "$driver" replay "$work" "$dir" "$2" $survey_modules
    compile "$dir" "$1" 1 verify
    cmp "$dir/evidence/network.ipse" "$dir/expected.ipse"
    cmp "$dir/survey.ipse" "$2"
    echo "Replayed $1 including open slices."
)

if [ "$#" -eq 3 ]; then
    replay "$2" "$work/snapshot.ipse"
else
    for mode in none all; do
        python3 "$driver" prepare "$work" "$work/$mode" $survey_modules
        compile "$work/$mode" "$mode" 0 bin
        replay "$mode" "$work/$mode/survey.ipse"
    done
    python3 "$driver" compare "$work"
fi
