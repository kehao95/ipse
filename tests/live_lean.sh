#!/bin/sh
# Same-run Lean transfer across independent processes and proof environments.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd -P)
base=$(cd "${1:?usage: sh tests/live_lean.sh BOOTSTRAP_WORK IPSE_LIVE}" && pwd -P)
live=$(cd "$(dirname "${2:?missing ipse-live binary}")" && pwd -P)/$(basename "$2")
. "$root/theory/env.sh"
work=$(mktemp -d /tmp/ipse-live-lean.XXXXXXXX)
echo "live Lean work=$work"
consumer=
producer=
cleanup() {
    rc=$?
    trap - EXIT
    if [ -n "$consumer" ]; then kill "$consumer" 2>/dev/null || :; fi
    if [ -n "$producer" ]; then kill "$producer" 2>/dev/null || :; fi
    if [ "$rc" -ne 0 ]; then
        for log in "$work"/*/*.log; do
            if [ -f "$log" ]; then head -c 4096 "$log" >&2; fi
        done
    fi
}
trap cleanup EXIT
unset IPSE_NET IPSE_REPLAY IPSE_SNAPSHOT IPSE_LIVE_CONTINUE IPSE_LIVE_STEPS IPSE_LIVE_STOP_AFTER_OFFER IPSE_LIVE_RESUME IPSE_LIVE_ROWS
cp "$root/bootstrap/"*.lean "$work/"
(
    cd "$work"
    for mod in Portable Ledger GenerateProof Bridge; do
        LEAN_PATH=. lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
    done
)
cp "$base/pass-0/Frontier.olean" "$work/"
export LEAN_PATH="$work$libs"
export IPSE_BIN="$base/bin" IPSE_LIVE="$live"
# Preserve the existing theory's types and definitions and withhold all
# theorems beginning with tree_mono. Both workers import only this Network.
awk '/^theorem tree_mono / {exit} {print}' "$root/theory/Network.lean" > "$work/Network.lean"
printf '\nend Rules\nend Ipse\n' >> "$work/Network.lean"
(cd "$work" && lean -DwarningAsError=true -o Network.olean Network.lean)
{
    printf '%s\n' 'import Bridge' 'import Network' 'namespace Ipse.Rules' \
        'variable {J U : Type} {R : Rules J U} {D : Finset U} {j : J} {n : ℕ}'
    awk '/^theorem tree_mono / {print; exit}' "$root/theory/Network.lean"
    rules=$(awk '$1 == "Network" && $2 == "tree_mono" {$1=$2=""; print}' "$root/bootstrap/targets")
    printf '  ipse_prove%s\n' "$rules"
    printf '%s\n' 'end Ipse.Rules'
} > "$work/Producer.lean"
cp "$root/bootstrap/cases/C.lean" "$work/C.lean"
sed -e 's/request/query/g' -e 's/fee/price/g' -e 's/available/allowed/g' \
    -e 's/(ok :/(permit :/' "$work/C.lean" > "$work/Renamed.lean"
sed -e 's/(fee : ℕ)/(fee other : ℕ)/' \
    -e 's/leaf request small fee/leaf request small other/' "$work/C.lean" > "$work/Mismatch.lean"

await_file() {
    attempts=0
    until [ -s "$1" ]; do
        attempts=$((attempts + 1))
        test "$attempts" -lt 300
        sleep 0.05
    done
}
set_case() {
    export IPSE_OUT="$work/$1" IPSE_LIVE_DB="$work/$1/session.ipse" IPSE_LIVE_POLLS=300
    mkdir "$IPSE_OUT"
}
run_lean() (
    file=$1.lean
    shift
    cd "$work"
    exec env "$@" lean -DElab.async=false -DwarningAsError=true "$file"
)
check_open() {
    grep -q 'Ipse live producer root unresolved' "$IPSE_OUT/producer.log"
    test -s "$IPSE_OUT/Ipse.Rules.tree_mono.open"
    test ! -e "$IPSE_OUT/Ipse.Rules.tree_mono.bundle"
}
check_used() {
    grep -q '^used ' "$IPSE_OUT/$1.live"
    grep -q '^ipse ' "$IPSE_OUT/consumer.log"
}
set_case same
# Start C with empty history and retain its actual graph and local context
# while a separate Lean worker elaborates and verifies an unfinished branch.
run_lean C IPSE_LIVE_MODE=consume > "$IPSE_OUT/consumer.log" 2>&1 &
consumer=$!
await_file "$IPSE_OUT/admit_request.waiting"
run_lean Producer IPSE_LIVE_MODE=produce IPSE_LIVE_CONTINUE="$IPSE_OUT/continue" > "$IPSE_OUT/producer.log" 2>&1 &
producer=$!
await_file "$IPSE_OUT/Ipse.Rules.tree_mono.prefix"
wait "$consumer"
consumer=
kill -0 "$producer"
check_used admit_request
test ! -e "$IPSE_OUT/Ipse.Rules.tree_mono.bundle"
touch "$IPSE_OUT/continue"
wait "$producer"
producer=
grep -q '^ipse Ipse.Rules.tree_mono ' "$IPSE_OUT/producer.log"
test -s "$IPSE_OUT/Ipse.Rules.tree_mono.bundle"
test "$(grep -c '^published J' "$IPSE_OUT/Ipse.Rules.tree_mono.live")" -ge 2
grep -q '^published J[0-9]* .*root open$' "$IPSE_OUT/Ipse.Rules.tree_mono.live"
grep -Eq '^matched [0-9]+ Ipse.Rules.tree_mono R[0-9]+ J[0-9]+' "$IPSE_OUT/admit_request.live"
grep -q '^J[0-9].*' "$IPSE_OUT/admit_request.waiting"
grep -q 'book.Tree large request fee' "$IPSE_OUT/admit_request.waiting"
grep -q '^R.*witness' "$IPSE_OUT/admit_request.waiting"
read_id=$(awk '/^used / {print $2, $3, $4; exit}' "$IPSE_OUT/admit_request.live")
set -- $read_id
grep -Eq "^matched $1 Ipse.Rules.tree_mono $2 $3 " "$IPSE_OUT/admit_request.live"
grep -q "^$3 " "$IPSE_OUT/admit_request.waiting"
grep -Eq '^publication expanded=[0-9]+ pending=\[[0-9]+' "$IPSE_OUT/Ipse.Rules.tree_mono.live"
steps=$(sed -n 's/^publication expanded=\([0-9]*\).*/\1/p' "$IPSE_OUT/Ipse.Rules.tree_mono.live")
first=$IPSE_OUT
export IPSE_LIVE_DB="$first/session.ipse"
mkdir "$work/verify"
cp "$IPSE_BIN/ipse" "$work/verify/"
run_lean C IPSE_BIN="$work/verify" IPSE_LIVE_MODE=replay > "$first/cold.log" 2>&1
cmp "$first/admit_request.live" "$first/admit_request.live.replay"

# Reverse publication and waiting, and change the consumer's local names.
set_case before
if run_lean Producer IPSE_LIVE_STOP_AFTER_OFFER=1 IPSE_LIVE_MODE=produce > "$IPSE_OUT/producer.log" 2>&1; then exit 1; fi
check_open
run_lean Renamed IPSE_LIVE_MODE=consume > "$IPSE_OUT/consumer.log" 2>&1
check_used admit_query

# Continue the producer from a saved publication boundary. The old row
# keeps its identity and only the remaining eligible subproofs are offered.
before_db=$IPSE_LIVE_DB
set_case producer-resume
export IPSE_LIVE_DB="$before_db"
run_lean Producer IPSE_LIVE_MODE=produce IPSE_LIVE_RESUME=1 > "$IPSE_OUT/producer.log" 2>&1
grep -q '^resumed expanded=' "$IPSE_OUT/Ipse.Rules.tree_mono.live"
if grep -q '^published J1 ' "$IPSE_OUT/Ipse.Rules.tree_mono.live"; then exit 1; fi
"$IPSE_LIVE" lean-read "$before_db" 0 test > "$IPSE_OUT/offers"
"$IPSE_LIVE" lean-read "$first/session.ipse" 0 test > "$IPSE_OUT/same-offers"
cmp "$IPSE_OUT/same-offers" "$IPSE_OUT/offers"

set_case mismatched
export IPSE_LIVE_DB="$first/session.ipse" IPSE_LIVE_POLLS=2
if run_lean Mismatch IPSE_LIVE_MODE=consume > "$IPSE_OUT/consumer.log" 2>&1; then exit 1; fi
grep -q 'Ipse live search unresolved' "$IPSE_OUT/consumer.log"
test ! -s "$IPSE_OUT/admit_request.bundle"

set_case corrupt
# Structurally valid transport with a closed but ill-typed declaration.
printf '%s\n' '["lean4",["c",[null,"True"],[]],["c",[null,"False"],[]],"bad proof",[],[1,["@R0"]]]' > "$IPSE_OUT/bad"
"$IPSE_LIVE" lean-put "$IPSE_LIVE_DB" corrupt "$IPSE_OUT/bad"
export IPSE_LIVE_POLLS=2
if run_lean C IPSE_LIVE_MODE=consume > "$IPSE_OUT/consumer.log" 2>&1; then exit 1; fi
grep -q '^rejected [0-9]* corrupt rejected by Lean kernel$' "$IPSE_OUT/admit_request.live"
grep -q 'Ipse live search unresolved' "$IPSE_OUT/consumer.log"

# No early publication, with precisely the producer's measured expansion
# budget, and the same consumer moves, frozen imports and native solver.
set_case withheld
if run_lean Producer IPSE_LIVE_STEPS="$steps" IPSE_LIVE_MODE=control-producer > "$IPSE_OUT/producer.log" 2>&1; then exit 1; fi
check_open
cmp "$first/Ipse.Rules.tree_mono.prefix" "$IPSE_OUT/Ipse.Rules.tree_mono.open"
export IPSE_LIVE_POLLS=2
if run_lean C IPSE_LIVE_MODE=consume > "$IPSE_OUT/consumer.log" 2>&1; then exit 1; fi
grep -q 'Ipse live search unresolved' "$IPSE_OUT/consumer.log"
cmp "$first/admit_request.waiting" "$IPSE_OUT/admit_request.waiting"
# Reconstruct a checkpoint from the mailbox in a new Lean process and
# then finish the previously unexpanded tasks.
set_case resume
if run_lean Producer IPSE_LIVE_STEPS=3 IPSE_LIVE_MODE=produce > "$IPSE_OUT/producer.log" 2>&1; then exit 1; fi
check_open
"$IPSE_LIVE" lean-load "$IPSE_LIVE_DB" Ipse.Rules.tree_mono > "$IPSE_OUT/saved"
test -s "$IPSE_OUT/saved"
run_lean Producer IPSE_LIVE_RESUME=1 IPSE_LIVE_MODE=produce > "$IPSE_OUT/resume.log" 2>&1
grep -q '^resumed expanded=3 pending=' "$IPSE_OUT/Ipse.Rules.tree_mono.live"
grep -q '^ipse Ipse.Rules.tree_mono ' "$IPSE_OUT/resume.log"
test -s "$IPSE_OUT/Ipse.Rules.tree_mono.bundle"

# Resume an unresolved consumer from a fresh output directory. Simplify the
# mailbox to one prior rejected row followed by the genuine producer offers.
set_case consumer-save
cp "$work/corrupt/bad" "$IPSE_OUT/bad"
"$IPSE_LIVE" lean-put "$IPSE_LIVE_DB" corrupt "$IPSE_OUT/bad"
if run_lean C IPSE_LIVE_MODE=consume IPSE_LIVE_POLLS=1 IPSE_LIVE_ROWS=1 > "$IPSE_OUT/consumer.log" 2>&1; then exit 1; fi
grep -q 'Ipse live search unresolved' "$IPSE_OUT/consumer.log"
saved_db=$IPSE_LIVE_DB
set_case consumer-resume
export IPSE_LIVE_DB="$saved_db"
run_lean Producer IPSE_LIVE_MODE=produce > "$IPSE_OUT/producer.log" 2>&1
run_lean C IPSE_LIVE_MODE=consume IPSE_LIVE_RESUME=1 > "$IPSE_OUT/consumer.log" 2>&1
check_used admit_request
grep -q '^resumed cursor=1 nodes=' "$IPSE_OUT/admit_request.live"
grep -q '^used 2 R' "$IPSE_OUT/admit_request.live"
cmp "$work/consumer-save/admit_request.waiting" "$IPSE_OUT/admit_request.waiting"

# A different question cannot take over the saved local obligations.
set_case consumer-config
export IPSE_LIVE_DB="$saved_db" IPSE_LIVE_POLLS=1
if run_lean Mismatch IPSE_LIVE_MODE=consume IPSE_LIVE_RESUME=1 > "$IPSE_OUT/consumer.log" 2>&1; then exit 1; fi
grep -q 'changed live Lean consumer environment or initial waits' "$IPSE_OUT/consumer.log"

# Even with a matching question, the committed row prefix must agree.
"$IPSE_LIVE" lean-load "$IPSE_LIVE_DB" admit_request |
    python3 -c 'import json, sys; data = json.load(sys.stdin); data[3] += 1; print(json.dumps(data, separators=(",", ":")))' > "$IPSE_OUT/changed-cursor"
"$IPSE_LIVE" lean-save "$IPSE_LIVE_DB" admit_request "$IPSE_OUT/changed-cursor"
if run_lean C IPSE_LIVE_MODE=consume IPSE_LIVE_RESUME=1 > "$IPSE_OUT/cursor.log" 2>&1; then exit 1; fi
grep -q 'changed live Lean consumer checkpoint prefix' "$IPSE_OUT/cursor.log"

# The leaf accessor keeps its Lean type and meaning, with a changed
# declaration body. The old proof still fits, but its frozen source differs.
set_case changed
export IPSE_LIVE_DB="$first/session.ipse" IPSE_LIVE_POLLS=2
mkdir "$work/changed-network"
awk '
    /^  leaf :/ {sub(/leaf :/, "leafImpl :")}
    /^namespace Rules/ {
        print "def Rules.leaf {J U : Type} (r : Rules J U) : J → Finset U → ℕ → Prop :="
        print "  fun j s k => r.leafImpl j s k"
    }
    {print}
' "$work/Network.lean" > "$work/changed-network/Network.lean"
(cd "$work/changed-network" && lean -DwarningAsError=true -o Network.olean Network.lean)
cp "$work/C.lean" "$work/changed-network/"
if (cd "$work/changed-network" &&
    LEAN_PATH="$work/changed-network:$LEAN_PATH" IPSE_LIVE_MODE=consume \
      lean -DElab.async=false -DwarningAsError=true C.lean) > "$IPSE_OUT/consumer.log" 2>&1; then exit 1; fi
grep -q '^rejected [0-9]* Ipse.Rules.tree_mono changed live Lean declarations$' "$IPSE_OUT/admit_request.live"
grep -q 'Ipse live search unresolved' "$IPSE_OUT/consumer.log"
echo 'Lean live transfer passed (late and early publication, renamed bindings, mismatch, kernel rejection, changed dependency, withheld publication, cold replay and producer/consumer checkpoint resume).'
