#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$(pwd)
tmp=$(mktemp -d /tmp/ipse-test.XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
sh build.sh "$tmp/bin"
cd "$tmp"
bin/rules
sh "$src/l2/small.sh" "$tmp/bin"
bin/records "$tmp"
bin/live-terms
bin/live-store
python3 "$src/tests/live_search.py" "$tmp/bin/ipse-live" "$tmp/bin/ipse"
python3 "$src/tests/live_growth.py" "$tmp/bin/ipse-live" "$tmp/bin/ipse"
python3 "$src/tests/live_goals.py" "$tmp/bin/ipse-live" "$tmp/bin/ipse"
python3 "$src/tests/live_binding.py" "$tmp/bin/ipse-live" "$tmp/bin/ipse"
python3 "$src/tests/live_exclusion.py" "$tmp/bin/ipse-live" "$tmp/bin/ipse"
python3 "$src/explore/test_joint.py"
sh "$src/tests/live_resume.sh" "$tmp/bin/ipse-live" "$tmp/bin/ipse"
python3 -B "$src/tests/generation/live.py" "$tmp/bin"
python3 -B "$src/tests/generation/check.py" "$tmp/bin/network"
sh "$src/tests/network.sh" "$tmp/bin/network"
sh "$src/tests/prove.sh" "$tmp/bin/prove" "$tmp/bin/ipse"
bin/examples in > generated
cut -d' ' -f1,2 "$src/tests/cases" > expected
cmp expected generated
(cd in && shasum -a 256 -c "$src/tests/questions.sha256" > /dev/null)
log=$tmp/log
expect() {
    want=$1; shift
    rc=0
    "$@" >"$log" 2>&1 || rc=$?
    if [ "$rc" != "$want" ]; then
        echo "expected $want, got $rc from $*" >&2
        cat "$log" >&2
        exit 1
    fi
}
contains() {
    grep -Fq "$1" "$log" || { echo "missing $1" >&2; cat "$log" >&2; exit 1; }
}
v=$tmp/bin/ipse

# Verification and replay run in separate processes. Even the negative
# examples are serialized and replayed, with no cached verdict on the wire.
while read -r n status diagnostic; do
    q=in/$n.question; p=in/$n.proof
    set --
    case "$n" in
        observation-square|observation-signed|observation-split-predictor) set -- --use gap.module;;
    esac
    expect "$status" "$v" check "$q" "$p" "$@" --save "$n.bundle"
    contains "$diagnostic"
    cp "$log" "$n.log"
    printf '%s ' "$n"; head -n1 "$log" | cut -c1-118
    if [ "$status" = 1 ]; then
        test ! -e "$n.bundle"
        {
            echo 'ipse1 bundle'
            sed '1d;$d' "$q"
            if [ "$#" -gt 0 ]; then sed -n '/^def IpseGap /p' gap.module; fi
            sed '1d' "$p"
        } > "$n.bundle"
    fi
    expect "$status" "$v" replay "$q" "$n.bundle"
    contains "$diagnostic"
    if [ "$status" = 0 ]; then
        sed '1d' "$n.log" > direct; sed '1d' "$log" > replay
        cmp direct replay
    else
        cmp "$n.log" "$log"
    fi
    if [ "$n" = observation-bits ]; then
        expect 0 "$v" export "$q" "$n.bundle" IpseGap gap.module
        grep -q '^def IpseGap ' gap.module
        grep -q '^given DistanceTriangle ' gap.module
        if grep -Eq 'Bits|Nat|Count|Last|Square|BitDistance|HalfOne' gap.module; then exit 1; fi
    fi
done < "$src/tests/cases"
grep -q '^used assumption integralPreservesPSD$' continuous-evolution.log
grep -q '^used assumption fundamentalTheorem$' continuous-evolution.log
grep -q '^used local 7$' continuous-evolution.log

# Move only the verifier, common lemma and recipient's own inputs.
mkdir receiver
cp "$v" gap.module in/observation-square.* receiver/
(
    cd receiver
    q=observation-square.question; p=observation-square.proof
    expect 1 ./ipse check "$q" "$p"
    contains 'unbound constant IpseGap'
    expect 0 ./ipse check "$q" "$p" --use gap.module --save second
    contains 'used definition IpseGap'
    cost=$(sed -n '1s/^accept steps=\([0-9]*\) .*/\1/p' "$log")
    expect 2 ./ipse check "$q" "$p" --use gap.module --steps "$((cost-1))"
    contains 'step budget'
    expect 0 ./ipse check "$q" "$p" --use gap.module --steps "$cost"
    cmp second ../observation-square.bundle
    mkdir clean
    cp ./ipse second "$q" clean/
    (cd clean && expect 0 ./ipse replay "$q" second && contains 'used definition IpseGap')
    sed '/^given DistanceTriangle /d' gap.module > omitted
    expect 1 ./ipse check "$q" "$p" --use omitted
    contains 'unbound constant DistanceTriangle'
    sed 's/^def Dist .*$/def Dist P @Real P @Real @Real L @Real L @Real #0/' "$q" > changed
    expect 1 ./ipse check changed "$p" --use gap.module
    contains 'changed prerequisite Dist'
    sed 's/^def IpseGap .*$/given IpseGap @Real/' gap.module > axiom
    expect 1 ./ipse check "$q" "$p" --use axiom
    contains 'import would add a primitive'
)

expect 1 "$v" replay in/shared-conditional.question shared-design.bundle
contains 'question mismatch'
sed 's/^def IpseGap .*$/given IpseGap @Real/' observation-bits.bundle > forged
expect 1 "$v" replay in/observation-bits.question forged
contains 'cannot add a primitive'
expect 1 "$v" export in/observation-bits.question observation-bits.bundle DistanceTriangle bogus
contains 'expected a used derived definition'
for law in fundamentalTheorem integralPreservesPSD outerPSD matrixSubAdd; do
    sed "/^given $law /d" in/continuous-evolution.question > weak
    expect 1 "$v" check weak in/continuous-evolution.proof
    contains "unbound constant $law"
done
expect 2 "$v" replay in/shared-design.question shared-design.bundle --steps 1
contains 'step budget'
expect 2 "$v" replay in/shared-design.question missing
contains 'cannot open'
sed '$d' shared-design.bundle > short
expect 2 "$v" replay in/shared-design.question short
contains 'incomplete record'
{ cat shared-design.bundle; echo 'accepted'; } > extra
expect 1 "$v" replay in/shared-design.question extra
contains 'trailing data'

# Type and type-family abbreviations can be shared without allowing Kind
# as a question goal. Only dependencies of the requested root travel.
printf '%s\n' 'ipse1 question' 'symbol D T' 'given a @D' 'goal @D' end > q
printf '%s\n' 'ipse1 proof' 'def Alias T @D' 'def F P @D T L @D @Alias' \
    'term A L A @F @a #0 @a' end > p
expect 0 "$v" check q p --save full
for root in Alias F; do
    expect 0 "$v" export q full "$root" mod
    if grep -q '^given a ' mod; then exit 1; fi
    sed '/^def Alias /d' p > leaner
    if [ "$root" = F ]; then sed '/^def /d' p > leaner; fi
    expect 0 "$v" check q leaner --use mod --save restored
    cmp full restored
done
echo 'Ipse isolated handoff, replay and tampering tests passed'
