#!/bin/sh
# Continue a checked prefix in a fresh branch. Input Lean files are trusted
# source code supplied by the researcher. The ledger itself is data only.
set -eu
if [ "$#" -lt 3 ]; then
    echo 'usage: sh grow.sh BOOTSTRAP_WORK PREFIX.horos|- QUESTION.lean ...' >&2
    exit 1
fi
base=$(cd "$1" && pwd -P)
src=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$src/.." && pwd -P)
. "$root/theory/env.sh"
export HOROS_BIN="$base/bin"
test -x "$HOROS_BIN/network" && test -f "$base/pass-0/Growth.olean" || {
    echo 'Run bootstrap/run.sh first and supply its work directory.' >&2; exit 1;
}
export LEAN_PATH="$base/pass-0:$base/support$libs"
work=$(mktemp -d /tmp/horos-branch.XXXXXXXX)
echo "branch=$work"
export HOROS_NET="$work/network.horos"
if [ "$2" != - ]; then
    cp "$2" "$HOROS_NET"
    "$HOROS_BIN/network" "$HOROS_NET"
fi
shift 2
if [ -n "${HOROS_SNAPSHOT:-}" ]; then
    cp "$HOROS_SNAPSHOT" "$work/expected.horos"
    export HOROS_SNAPSHOT="$work/expected.horos" HOROS_REPLAY=1
    "$HOROS_BIN/network" "$HOROS_SNAPSHOT"
else
    export HOROS_REPLAY=0
fi
i=0
for q do
    i=$((i + 1))
    export HOROS_OUT="$work/$i"
    mkdir "$HOROS_OUT"
    cp "$q" "$HOROS_OUT/Query.lean"
    rc=0
    (cd "$HOROS_OUT" && lean -DElab.async=false -DwarningAsError=true Query.lean) || rc=$?
    if [ -e "$HOROS_NET" ]; then "$HOROS_BIN/network" "$HOROS_NET"; fi
    if [ "$rc" -ne 0 ]; then exit "$rc"; fi
    test -s "$HOROS_NET" && test -e "$(find "$HOROS_OUT" -name '*.bundle' -print -quit)" || {
        echo 'No Horos proof generated for this query.' >&2; exit 1;
    }
done
if [ "$HOROS_REPLAY" = 1 ]; then cmp "$HOROS_SNAPSHOT" "$HOROS_NET"; fi
