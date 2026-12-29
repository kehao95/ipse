#!/bin/sh
# Rebuild with selected proof bodies withheld. The second build can also
# run on its own, without the native search programs or first-pass oleans.
set -eu
src=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$src/.." && pwd -P)
. "$root/theory/env.sh"

work=$(mktemp -d /tmp/ipse-bootstrap.XXXXXXXX)
echo "work=$work"
export IPSE_BIN="$work/bin"
export IPSE_OUT="$work/evidence" IPSE_POLICY=all
unset IPSE_SNAPSHOT IPSE_NET origin
mkdir "$IPSE_OUT"
if [ "$#" -eq 2 ] && [ "$1" = --replay ]; then
    if [ -d "$2" ]; then
        cmp "$src/targets" "$2/targets"
        snapshot=$2/network.ipse
    else
        snapshot=$2
    fi
    cp "$snapshot" "$work/snapshot.ipse"
    if [ -d "$2" ]; then
        # The directory form also checks the original per-question material.
        origin=$(cd "$2" && pwd -P)
    fi
elif [ "$#" -ne 0 ]; then
    echo 'usage: sh bootstrap/run.sh [--replay FILE.ipse|EVIDENCE_DIR]' >&2
    exit 1
fi

# Freeze a single proof-free template before either compilation. Never
# read Lean code or binaries from the supplied evidence directory.
mkdir "$work/support" "$work/template"
cp "$src/Portable.lean" "$src/Ledger.lean" "$src/GenerateProof.lean" "$src/Bridge.lean" "$src/targets" "$src/replace.awk" "$src/Observe.lean" \
   "$src/observe.sh" "$work/support/"
if [ "$#" -eq 0 ]; then
    cp "$src/observe.cpp" "$src/controls.sh" "$work/support/"
fi
src=$work/support
cp "$src/targets" "$IPSE_OUT/"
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
    sh "$root/build.sh" "$IPSE_BIN" --search
else
    sh "$root/build.sh" "$IPSE_BIN" --network-only
    "$IPSE_BIN/network" "$work/snapshot.ipse"
fi
(cd "$src" && for m in Portable Ledger GenerateProof Bridge; do
    LEAN_PATH=. lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done)

compile() (
    export IPSE_REPLAY="$1"
    dir=$work/pass-$1
    mkdir "$dir"
    cd "$dir"
    export LEAN_PATH="$dir:$src$libs"
    export IPSE_NET="$IPSE_OUT/network.ipse"
    if [ "$1" = 1 ]; then
        export IPSE_SNAPSHOT="$work/snapshot.ipse"
        for pat in 010 011; do
            awk -v key="series.$pat" '$1=="data" && $2==key {print $3,$4,$5}' "$IPSE_SNAPSHOT" > "$IPSE_OUT/$pat"
        done
    fi
    cp "$work/template/"*.lean .
    for mod in $theory_modules; do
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
    awk '/^ipse .* nodes=[0-9]+ edges=/ {print $2}' ./*.log | LC_ALL=C sort > used
    for b in "$IPSE_OUT"/*.bundle; do basename "$b" .bundle; done | LC_ALL=C sort > expected
    test "$(wc -l < used)" -eq "$count"
    cmp used expected
    for pat in 010 011; do
        awk -v key="series.$pat" '{print "data",key,$0}' "$IPSE_OUT/$pat" >> "$IPSE_NET"
    done
    "$IPSE_BIN/network" "$IPSE_NET"
)

if [ "$#" -eq 0 ]; then
    sh "$root/tests/network.sh" "$IPSE_BIN/network"
    sh "$root/tests/prove.sh" "$IPSE_BIN/prove" "$IPSE_BIN/ipse"
    compile 0
    LEAN_PATH="$work/pass-0:$src$libs" sh "$src/controls.sh" "$work"
    (
        cd "$work"
        export IPSE_OUT="$work/control" IPSE_REPLAY=0 LEAN_PATH="$work/pass-0:$src$libs"
        mkdir "$IPSE_OUT"
        # Same obligations, but no automatic access to earlier reconstructions.
        if lean -DwarningAsError=true Cold.lean > cold.log 2>&1; then exit 1; fi
        test "$(grep -c 'error:' cold.log)" -eq 1
        grep -Fq 'error: Ipse search failed: unresolved search ' cold.log
        test -s "$IPSE_OUT/Ipse.Rules.tree_mono.bundle"
        test ! -e "$IPSE_OUT/Ipse.Rules.reachable_mono.bundle"
        # Identical conclusion and proof topology, swapped local bindings.
        printf '%s\n' 'import Bridge' 'theorem obs (P Q : Prop) (_a : P) (_b : Q) : True → P := by ipse_prove' > A.lean
        sed 's/(_a : P) (_b : Q)/(_a : Q) (_b : P)/' A.lean > B.lean
        lean -DwarningAsError=true A.lean
        if IPSE_REPLAY=1 lean -DwarningAsError=true B.lean > swapped.log 2>&1; then exit 1; fi
        test "$(grep -c 'error:' swapped.log)" -eq 1
        grep -Fq 'error: changed obligations' swapped.log
    )
    mkdir "$work/verify"
    cp "$IPSE_BIN/ipse" "$IPSE_BIN/network" "$work/verify/"
    cp "$IPSE_OUT/network.ipse" "$work/snapshot.ipse"
    export IPSE_OUT="$work/replay"
    mkdir "$IPSE_OUT"
    export IPSE_BIN="$work/verify"
fi
compile 1
cmp "$work/snapshot.ipse" "$IPSE_OUT/network.ipse"
if [ "$#" -eq 0 ]; then
    origin=$work/evidence
fi
if [ -n "${origin:-}" ]; then
    for f in "$IPSE_OUT"/*.term "$IPSE_OUT"/*.map "$IPSE_OUT"/*.bundle "$IPSE_OUT"/*.question "$IPSE_OUT/010" "$IPSE_OUT/011"; do
        cmp "$f" "$origin/${f##*/}"
    done
fi
echo "Replayed $count theorem proofs and two observation proofs."
