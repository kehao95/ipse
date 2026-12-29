#!/bin/sh
# Rebuild with selected proof bodies withheld. The second build can also
# run on its own, without the native search programs or first-pass oleans.
set -eu
src=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$src/.." && pwd -P)
. "$root/theory/env.sh"

work=$(mktemp -d /tmp/horos-bootstrap.XXXXXXXX)
echo "work=$work"
export HOROS_BIN="$work/bin"
export HOROS_OUT="$work/evidence" HOROS_POLICY=all
unset HOROS_SNAPSHOT HOROS_NET origin
mkdir "$HOROS_OUT"
if [ "$#" -eq 2 ] && [ "$1" = --replay ]; then
    if [ -d "$2" ]; then
        cmp "$src/targets" "$2/targets"
        snapshot=$2/network.horos
    else
        snapshot=$2
    fi
    cp "$snapshot" "$work/snapshot.horos"
    if [ -d "$2" ]; then
        # The directory form also checks the original per-question material.
        origin=$(cd "$2" && pwd -P)
    fi
elif [ "$#" -ne 0 ]; then
    echo 'usage: sh bootstrap/run.sh [--replay FILE.horos|EVIDENCE_DIR]' >&2
    exit 1
fi

# Freeze a single proof-free template before either compilation. Never
# read Lean code or binaries from the supplied evidence directory.
mkdir "$work/support" "$work/template"
cp "$src/Portable.lean" "$src/Ledger.lean" "$src/Bridge.lean" "$src/targets" "$src/replace.awk" "$src/Observe.lean" \
   "$src/observe.sh" "$work/support/"
if [ "$#" -eq 0 ]; then
    cp "$src/observe.cpp" "$src/controls.sh" "$work/support/"
fi
src=$work/support
cp "$src/targets" "$HOROS_OUT/"
count=$(wc -l < "$src/targets" | tr -d ' ')
for f in "$root"/theory/*.lean; do
    file=${f##*/}
    mod=${file%.lean}
    if grep -q "^$mod " "$src/targets"; then
        awk -v mod="$mod" -f "$src/replace.awk" "$src/targets" "$f" > "$work/template/$file"
        if [ "$mod" = Network ] && [ "$#" -eq 0 ]; then
            cp "$work/template/$file" "$work/Cold.lean"
        fi
    else
        cp "$f" "$work/template/"
    fi
done
sh "$src/observe.sh" "$work/template" --prepare
if [ "$#" -eq 0 ]; then
    sh "$root/build.sh" "$HOROS_BIN" --search
else
    sh "$root/build.sh" "$HOROS_BIN" --network-only
    "$HOROS_BIN/network" "$work/snapshot.horos"
fi
(cd "$src" && for m in Portable Ledger Bridge; do
    LEAN_PATH=. lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done)

compile() (
    export HOROS_REPLAY="$1"
    dir=$work/pass-$1
    mkdir "$dir"
    cd "$dir"
    export LEAN_PATH="$dir:$src$libs"
    export HOROS_NET="$HOROS_OUT/network.horos"
    if [ "$1" = 1 ]; then
        export HOROS_SNAPSHOT="$work/snapshot.horos"
        for pat in 010 011; do
            awk -v key="series.$pat" '$1=="data" && $2==key {print $3,$4,$5}' "$HOROS_SNAPSHOT" > "$HOROS_OUT/$pat"
        done
    fi
    cp "$work/template/"*.lean .
    for mod in Discovery History Binding Residual Series Frontier Network Table Greedy Cost Fair Schedule Choices Growth; do
        if [ "$mod" = Series ]; then
            sh "$src/observe.sh" "$dir"
        else
            if ! lean -DElab.async=false -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1; then
                cat "$mod.log" >&2
                exit 1
            fi
            cat "$mod.log"
        fi
    done
    lean -DwarningAsError=true Audit.lean
    # Every expected bundle must have been consumed exactly once.
    awk '/^horos .* nodes=[0-9]+ edges=/ {print $2}' ./*.log | LC_ALL=C sort > used
    for b in "$HOROS_OUT"/*.bundle; do basename "$b" .bundle; done | LC_ALL=C sort > expected
    test "$(wc -l < used)" -eq "$count"
    cmp used expected
    for pat in 010 011; do
        awk -v key="series.$pat" '{print "data",key,$0}' "$HOROS_OUT/$pat" >> "$HOROS_NET"
    done
    "$HOROS_BIN/network" "$HOROS_NET"
)

if [ "$#" -eq 0 ]; then
    sh "$root/tests/network.sh" "$HOROS_BIN/network"
    sh "$root/tests/prove.sh" "$HOROS_BIN/prove" "$HOROS_BIN/horos"
    compile 0
    LEAN_PATH="$work/pass-0:$src$libs" sh "$src/controls.sh" "$work"
    (
        cd "$work"
        export HOROS_OUT="$work/control" HOROS_REPLAY=0 LEAN_PATH="$work/pass-0:$src$libs"
        mkdir "$HOROS_OUT"
        # Same obligations, but no automatic access to earlier reconstructions.
        if lean -DwarningAsError=true Cold.lean > cold.log 2>&1; then exit 1; fi
        test "$(grep -c 'error:' cold.log)" -eq 1
        grep -Fq 'error: Horos search failed: unresolved search ' cold.log
        test -s "$HOROS_OUT/Horos.Rules.tree_mono.bundle"
        test ! -e "$HOROS_OUT/Horos.Rules.reachable_mono.bundle"
        # Identical conclusion and proof topology, swapped local bindings.
        printf '%s\n' 'import Bridge' 'theorem obs (P Q : Prop) (_a : P) (_b : Q) : True → P := by horos_prove' > A.lean
        sed 's/(_a : P) (_b : Q)/(_a : Q) (_b : P)/' A.lean > B.lean
        lean -DwarningAsError=true A.lean
        if HOROS_REPLAY=1 lean -DwarningAsError=true B.lean > swapped.log 2>&1; then exit 1; fi
        test "$(grep -c 'error:' swapped.log)" -eq 1
        grep -Fq 'error: changed obligations' swapped.log
    )
    mkdir "$work/verify"
    cp "$HOROS_BIN/horos" "$HOROS_BIN/network" "$work/verify/"
    cp "$HOROS_OUT/network.horos" "$work/snapshot.horos"
    export HOROS_OUT="$work/replay"
    mkdir "$HOROS_OUT"
    export HOROS_BIN="$work/verify"
fi
compile 1
cmp "$work/snapshot.horos" "$HOROS_OUT/network.horos"
if [ "$#" -eq 0 ]; then
    origin=$work/evidence
fi
if [ -n "${origin:-}" ]; then
    for f in "$HOROS_OUT"/*.term "$HOROS_OUT"/*.map "$HOROS_OUT"/*.bundle "$HOROS_OUT"/*.question "$HOROS_OUT/010" "$HOROS_OUT/011"; do
        cmp "$f" "$origin/${f##*/}"
    done
fi
echo "Replayed $count theorem proofs and two observation proofs."
