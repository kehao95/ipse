#!/bin/sh
# Use a new environment for replay, without the proof search program.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd -P)
. "$root/theory/env.sh"
work=$(mktemp -d /tmp/ipse-generation.XXXXXXXX)
echo "work=$work"
unset IPSE_LIVE_MODE IPSE_SNAPSHOT IPSE_REPLAY
if [ $# = 1 ]; then
    mkdir "$work/bin"
    for f in network ipse prove; do cp "$1/$f" "$work/bin/"; done
else
    sh "$root/build.sh" "$work/bin" --search
fi
mkdir "$work/verify"
cp "$work/bin/network" "$work/bin/ipse" "$work/verify/"
cd "$work"
export IPSE_POLICY=parts IPSE_GENERATION=1
for mode in find check; do
    mkdir "$mode"
    cd "$mode"
    export LEAN_PATH=$PWD IPSE_OUT=$PWD IPSE_NET=$PWD/network.ipse
    for mod in Portable Ledger GenerateProof Bridge; do
        cp "$root/bootstrap/$mod.lean" .
        lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
    done
    if [ "$mode" = find ]; then
        export IPSE_BIN=$work/bin
    else
        export IPSE_BIN=$work/verify IPSE_REPLAY=1 IPSE_SNAPSHOT=$work/find/network.ipse
    fi
    cp "$root/tests/generation/Joint.lean" .
    lean -DElab.async=false -DwarningAsError=true Joint.lean >log || { cat log; exit 1; }
    test "$(grep -c 'does not depend on any axioms' log)" = 3
    "$IPSE_BIN/network" "$IPSE_NET" > report
    grep -Eq 'closed=3 open=0 .*nonroot_refs=[1-9]' report
    grep -Fq '"induct[3]"' "$IPSE_NET"
    python3 - <<'PY'
import pathlib
s = pathlib.Path('network.ipse').read_text().split('\nend\n')
edges = [line for line in s[0].splitlines() if line.startswith('edge ')]
routes = [e.split()[3] for e in edges if 'project-family' in e]
assert len(routes) == 2 and routes[0] == routes[1]
family, = [i for i,e in enumerate(edges) if 'induct[2]' in e]
assert edges[family].split()[1] == routes[0]
tree = next(x.split()[1:] for x in s[0].splitlines() if x.startswith('tree '))
assert tree.count(str(family)) == 2
second = [line for line in s[1].splitlines() if line.startswith('edge ')]
used = next(x.split()[1:] for x in s[1].splitlines() if x.startswith('tree '))
assert any(f' 0/{family} ' in second[int(k)] for k in used)
PY
    cd ..
done
cmp find/network.ipse check/network.ipse
cd find
export IPSE_BIN=$work/bin IPSE_REPLAY=0 IPSE_NET="$PWD/open.ipse"
unset IPSE_SNAPSHOT
cp "$root/tests/generation/Absent.lean" .
if lean -DElab.async=false Absent.lean >negative 2>&1; then exit 1; fi
test "$(grep -c 'unresolved search' negative)" = 2
"$IPSE_BIN/network" "$IPSE_NET" | grep -q 'closed=0 open=2'
test ! -e missing.bundle && test ! -e loop.bundle
echo 'Generated mutual invariants, projected reuse, negative controls and replay passed.'
