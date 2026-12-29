#!/bin/sh
# Continue a checked prefix in a fresh branch. Input Lean files are trusted
# source code supplied by the researcher. The ledger itself is data only.
set -eu
if [ "$#" -lt 3 ]; then
    echo 'usage: sh grow.sh BOOTSTRAP_WORK PREFIX.ipse|- QUESTION.lean ...' >&2
    exit 1
fi
base=$(cd "$1" && pwd -P)
src=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$src/.." && pwd -P)
. "$root/theory/env.sh"
export IPSE_BIN="$base/bin"
test -x "$IPSE_BIN/network" && test -f "$base/pass-0/Growth.olean" || {
    echo 'Run bootstrap/run.sh first and supply its work directory.' >&2; exit 1;
}
export LEAN_PATH="$base/pass-0:$base/support$libs"
work=$(mktemp -d /tmp/ipse-branch.XXXXXXXX)
echo "branch=$work"
export IPSE_NET="$work/network.ipse"
if [ "$2" != - ]; then
    cp "$2" "$IPSE_NET"
    "$IPSE_BIN/network" "$IPSE_NET"
fi
shift 2
if [ -n "${IPSE_SNAPSHOT:-}" ]; then
    cp "$IPSE_SNAPSHOT" "$work/expected.ipse"
    export IPSE_SNAPSHOT="$work/expected.ipse" IPSE_REPLAY=1
    "$IPSE_BIN/network" "$IPSE_SNAPSHOT"
else
    export IPSE_REPLAY=0
fi
i=0
for q do
    i=$((i + 1))
    export IPSE_OUT="$work/$i"
    mkdir "$IPSE_OUT"
    cp "$q" "$IPSE_OUT/Query.lean"
    rc=0
    (cd "$IPSE_OUT" && lean -DElab.async=false -DwarningAsError=true Query.lean) || rc=$?
    if [ -e "$IPSE_NET" ]; then "$IPSE_BIN/network" "$IPSE_NET"; fi
    if [ "$rc" -ne 0 ]; then exit "$rc"; fi
    test -s "$IPSE_NET" && test -e "$(find "$IPSE_OUT" -name '*.bundle' -print -quit)" || {
        echo 'No Ipse proof generated for this query.' >&2; exit 1;
    }
done
if [ "$IPSE_REPLAY" = 1 ]; then cmp "$IPSE_SNAPSHOT" "$IPSE_NET"; fi
