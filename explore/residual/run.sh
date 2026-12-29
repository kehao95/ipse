#!/bin/sh
# Public H4 regressions. All discovery inputs are questions, never proofs.
set -eu
export LC_ALL=C
cd "$(dirname "$0")/../.."
work=$(mktemp -d /tmp/horos-residual-run.XXXXXXXX)
echo "work=$work"
sh explore/run.sh > "$work/h4.log"
up=$(sed -n '1s/^work=//p' "$work/h4.log")
id=$(sed -n 's/^recovered=//p' "$work/h4.log")
v=$up/bin/horos
for t in freeze search controls; do
    "${CXX:-c++}" -std=c++20 -Wall -Wextra -Werror -pedantic -I. -Icore ${CXXFLAGS:--O2} \
        "explore/residual/$t.cpp" "$up/bin/kernel.o" "$up/bin/record.o" -o "$work/$t"
done
cd "$work"
mkdir problems
./freeze "$up/in/observation-bits.question" "$up/discovery/library/$id.module" gap
./freeze gap.question restore gap.old
./controls gap.question gap.old .
# Independently fix both the original goal and the withdrawal contract.
cases="gap double zero chain mid weighted readout compound shift"
for t in $cases obstruction; do
    "$v" replay "$t.question" "$t.bundle" > "$t.source"
    case "$t" in
        gap|double|zero|chain) mode=metric ;;
        *) mode=base ;;
    esac
    ./freeze "$t.question" "$mode" "problems/$t.target"
    cp "$t.question" "problems/$t.question"
    if [ "$mode" = metric ]; then
        ./freeze "$t.question" restore "$t.old"
        grep '^goal ' "$t.question" > first
        grep '^goal ' "$t.old" > restored
        cmp first restored
    else
        cp "$t.question" "$t.old"
    fi
done
./freeze gap.question base problems/base.target
(cd problems && shasum -a 256 *.question *.target) > seal
(cd problems && shasum -a 256 -c - <<'SEALED'
179b400b25a66529c84dd3a876b454066df015e1124d73815d98aedb1be4cf3b  mid.question
6d935fb4d9766f6bbcce47345d8036e114064823a59a4b3f36b21612535cb1b5  mid.target
7a92ee6bde3b60b5fedfa8edff3d395eb9db50229489bc72bbdda8ca116dedf4  weighted.question
27405cdda8993936d062498102652368ea38b658f71a79795c883b9ab8c00a5e  readout.question
30b4194f083617b98e1a965fcc448d1a758ea3af90bf1d9aa7c477f8dd7c8e39  shift.question
62dc5703f3f2b2644e0d76ba282dcb7ba9d4471e298c70224f80daef30845458  obstruction.question
SEALED
)
for t in $cases; do
    echo "$t"
    (cd problems && ../search "$t.question" "$t.target" "$t") > "$t.report"
    cat "$t.report"
    "$v" check "problems/$t.target" "problems/$t.proof" --save "$t.result" > "$t.log"
    "$v" replay "problems/$t.target" "$t.result" > "$t.replay"
    for name in Correction Upper Attained Least Nonnegative Vanishes Recover; do
        grep -qx "used definition $name" "$t.replay"
    done
    # Take the generalized theorem from the accepted solution, never from
    # the old proof or a local duplicate of the proposed upper bound.
    "$v" export "problems/$t.target" "$t.result" Upper "$t.module" > "$t.export"
    "$v" check "$t.old" "problems/$t.recover" --use "$t.module" --save "$t.derived" > "$t.derived.log"
    "$v" replay "$t.old" "$t.derived" > "$t.restored"
    grep -qx 'used definition Upper' "$t.restored"
    # A syntactic zero needs only AddZero. Nonzero formulas must actually
    # use their vanishing proof on the restored premise.
    if grep -Fq 'correction=0 ' "$t.report"; then
        if grep -qx 'used definition Vanishes' "$t.restored"; then exit 1; fi
    else
        grep -qx 'used definition Vanishes' "$t.restored"
    fi
    grep -qx 'used definition Recover' "$t.restored"
done
# Evaluate results only after discovery. This also checks shuffled binders.
grep -Fq 'correction=Dist(#2,#3) ' gap.report
grep -Fq 'correction=Add(Dist(#4,#5),Dist(#4,#5)) ' double.report
grep -Fq 'correction=0 ' zero.report
grep -Fq 'correction=Add(Dist(#0,#3),Dist(#0,#5)) ' chain.report
expect() {
    status=$1; shift
    rc=0; "$@" > negative.log 2>&1 || rc=$?
    if [ "$rc" != "$status" ]; then cat negative.log >&2; exit 1; fi
}
# Same theorem does not imply availability of the additional metric rules.
expect 1 "$v" check problems/base.target problems/gap.proof
grep -q 'unbound constant' negative.log
expect 2 ./search problems/gap.question problems/base.target pending
grep -q 'unbound constant' negative.log
if grep -q 'correction=' negative.log; then exit 1; fi
test ! -e pending.proof
# Alter a function and a witness independently. The rest of the certificate
# is unchanged, so the single receipt must reject both.
sed '/^def Correction /s/A A @Dist #0 #1$/@Zero/' problems/gap.proof > damaged
expect 1 "$v" check problems/gap.target damaged
sed '/^def Choice_1 /s/#1$/#0/' problems/gap.proof > damaged
expect 1 "$v" check problems/gap.target damaged
expect 1 "$v" check gap.old problems/gap.recover
grep -q 'unbound constant Upper' negative.log
expect 1 "$v" check gap.question problems/gap.recover --use gap.module
grep -Fq 'missing prerequisite PlusComm' negative.log
incomplete() {
    topic=$1; shift
    expect 2 ./search "problems/$topic.question" "problems/$topic.target" pending "$@"
    grep -q 'no certificate in finite search' negative.log
    test ! -e pending.proof && test ! -e pending.recover
}
# Compare with the same proof methods, allowing only existing points or
# limiting the syntax available to the witness enumerator.
for t in mid weighted readout shift obstruction; do incomplete "$t" 0; done
incomplete mid 1
incomplete mid 3 Half
incomplete mid 3 Add
incomplete weighted 3
incomplete readout 2 reuse
incomplete shift 2 Neg
incomplete obstruction 5
grep -Fq 'cost=2 ' shift.report
grep -Fq 'cost=2 ' mid.report
grep -Fq 'cost=4 ' weighted.report
grep -Fq 'cost=2 ' readout.report
grep -Fq 'cost=0 ' compound.report
grep -qx 'used definition AddInverse' compound.replay
expect 1 ./search problems/mid.question problems/mid.target pending 3 HalF
grep -q 'unknown constructor' negative.log
sed '/^given PlusAssoc /d' problems/mid.target > weak.target
expect 2 ./search problems/mid.question weak.target pending
if grep -q 'correction=' negative.log; then exit 1; fi
test ! -e pending.proof
./search problems/mid.question problems/mid.target rerun 2 > rerun.log
cmp problems/mid.proof rerun.proof
# The constructor, correction and derived algebra all carry evidence.
for field in Choice_1 Correction; do
    sed "/^def $field /s/L @Real L @Real .*/L @Real L @Real @Zero/" problems/mid.proof > damaged
    expect 1 "$v" check problems/mid.target damaged
done
sed '/^def AbsDouble /d' problems/mid.proof > damaged
expect 1 "$v" check problems/mid.target damaged
grep -q 'unbound constant AbsDouble' negative.log
(cd problems && shasum -a 256 -c ../seal > /dev/null)
echo 'Residual certificates, witness construction, restoration and negative controls passed'
