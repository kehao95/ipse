#!/bin/sh
# The oracle knows only which premises overlap, never how to prove the goal.
set -eu
prove=${1:?absolute path to prove}
verify=${2:?absolute path to horos}
work=$(mktemp -d /tmp/horos-prove.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
cd "$work"

expect() {
    want=$1; shift
    rc=0
    "$@" >log 2>&1 || rc=$?
    if [ "$rc" -ne "$want" ]; then
        echo "expected $want, got $rc from $*" >&2
        cat log >&2
        exit 1
    fi
}
solve() {
    expect 0 "$prove" "$1.q" "$1.p"
    expect 0 "$verify" check "$1.q" "$1.p" --save "$1.bundle"
    expect 0 "$verify" replay "$1.q" "$1.bundle"
}
pending() {
    expect 2 "$prove" "$1.q" "$1.p" --steps 10000
    grep -q '^unresolved ' log
    test ! -e "$1.p"
}

# Exhaust all pairs of subsets of a three-element set. Reverse order for
# the second arm. Either arm in isolation can offer an incompatible first hit.
for l in 0 1 2 3 4 5 6 7; do
    for r in 0 1 2 3 4 5 6 7; do
        name=$l-$r
        {
            echo 'horos1 question'
            echo 'symbol D T'
            echo 'symbol L P @D T'
            echo 'symbol R P @D T'
            echo 'symbol J T'
            echo 'given k P @D P A @L #0 P A @R #0 @J'
            for i in 1 2 4; do
                echo "given d$i @D"
                if [ $((l & i)) -ne 0 ]; then echo "given a$i A @L @d$i"; fi
            done
            for i in 4 2 1; do
                if [ $((r & i)) -ne 0 ]; then echo "given b$i A @R @d$i"; fi
            done
            printf '%s\n' 'goal @J' end
        } >"$name.q"
        if [ $((l & r)) -ne 0 ]; then
            solve "$name"
        else
            pending "$name"
            grep -q '^unresolved search ' log
        fi
    done
done

# The only shared witness of 3-6 is d2. Withdrawing b2 disconnects 3-4.
# An additional route reconnects the question without changing the goal.
expect 0 "$verify" replay 3-6.q 3-6.bundle
grep -q '^used assumption d2$' log
expect 1 "$verify" check 3-4.q 3-6.p
expect 1 "$verify" replay 3-4.q 3-6.bundle
grep -q 'question mismatch' log
sed '/^goal/i\
given bridge P @D P A @L #0 A @R #0
' 3-4.q >bridge.q
solve bridge
grep -q '^used assumption bridge$' log

# Rename every symbol and exchange the order of the two premises.
sed -e 's/P A @L #0 P A @R #0/P A @R #0 P A @L #0/' \
    -e 's/D/Z/g; s/L/U/g; s/R/V/g; s/J/W/g; s/k/x/g; s/d\([124]\)/m\1/g' \
    -e 's/a\([124]\)/y\1/g; s/b\([124]\)/z\1/g' 3-6.q >renamed.q
solve renamed
expect 2 "$prove" renamed.q tiny.p --steps 1
grep -q '^unresolved budget' log
test ! -e tiny.p

# Outer locals supply a tempting but wrong design. Each fresh argument
# must be used with the local evidence introduced for that same argument.
cat >scope.q <<'EOF'
horos1 question
symbol A T
symbol B P @A T
symbol C P @A T
symbol E P @A T
local @A
local A @B #0
local P @A P A @B #2 A @C #2
local P @A P A @C #3 A @E #3
goal P @A P A @B #4 A @E #4
end
EOF
solve scope
grep -q '^used local 2$' log
grep -q '^used local 3$' log
sed 's/^goal .*/goal P @A A @E #4/' scope.q >escape.q
pending escape
sed 's/^goal .*/goal P @A A @E #5/' scope.q >invalid.q
expect 1 "$prove" invalid.q invalid.p
test ! -e invalid.p
# All names resolve, but a concrete object cannot be used as a type.
printf '%s\n' 'horos1 question' 'symbol D T' 'given d @D' 'goal @d' end >ill.q
expect 1 "$prove" ill.q ill.p
test ! -e ill.p

# The first slot in a declaration and the first local slot are independent.
# Repeated occurrences in one result require exactly the same substitution.
printf '%s\n' 'horos1 question' 'symbol D T' 'symbol Pair P @D P @D T' \
    'given diag P @D A A @Pair #0 #0' 'local @D' 'local @D' \
    'goal A A @Pair #0 #1' end >off.q
pending off
sed 's/^goal .*/goal A A @Pair #1 #1/' off.q >on.q
solve on
grep -q '^used local 1$' log
expect 1 "$verify" check off.q on.p

# The required function now occurs inside another premise. Its fresh
# assumptions must be discharged before applying the outer rule.
printf '%s\n' 'horos1 question' 'symbol X T' 'symbol Y T' 'symbol Z T' \
    'symbol W T' 'given f P @X @Y' 'given g P @Y @Z' \
    'given use P P @X @Z @W' 'goal @W' end >nested.q
solve nested
grep -q '^used assumption use$' log

# A later premise observes the supplied function itself. Its eta expansion
# has the right function type, but it does not satisfy the same predicate.
cat >eta.q <<'EOF'
horos1 question
symbol A T
symbol B T
symbol K P P @A @B T
symbol J T
given f P @A @B
given same A @K @f
given use P P @A @B P A @K #0 @J
goal @J
end
EOF
solve eta
grep -q '^term A A @use @f @same$' eta.p
sed 's/@f @same/L @A A @f #0 @same/' eta.p >expanded.p
expect 1 "$verify" check eta.q expanded.p
# The same issue occurs with local functions, whose binder slots differ
# from the slot in the quantified rule.
sed '/^given f/d; /^given same/d; /^goal/i\
local @A\
local P @A @B\
local A @K #1
' eta.q >local.q
solve local
grep -q '^term A A @use #1 #2$' local.p

# Proof output is create-only, except for an identical repeat.
cp eta.q original
ln eta.q alias.q
expect 1 "$prove" eta.q eta.q
expect 1 "$prove" eta.q alias.q
cmp original eta.q
expect 1 "$prove" eta.q nested.p
expect 0 "$verify" check nested.q nested.p
expect 0 "$prove" eta.q eta.p
expect 2 "$prove" missing.q missing.p
sed '$d' eta.q >truncated.q
expect 2 "$prove" truncated.q truncated.p
test ! -e missing.p
test ! -e truncated.p

# The shallow path doubles the previous proof at each level. The 40-step
# chain has only 81 proof nodes, independently of whether that path exists.
{
    echo 'horos1 question'
    i=0
    while [ "$i" -le 18 ]; do echo "symbol A$i T"; i=$((i+1)); done
    i=0
    while [ "$i" -lt 40 ]; do echo "symbol B$i T"; i=$((i+1)); done
    i=0
    while [ "$i" -lt 18 ]; do
        echo "given fork$i P @A$i P @A$i @A$((i+1))"
        i=$((i+1))
    done
    i=0
    while [ "$i" -lt 39 ]; do
        echo "given next$i P @B$i @B$((i+1))"
        i=$((i+1))
    done
    printf '%s\n' 'given ender P @B39 @A18' 'given seed @A0' 'given start @B0' 'goal @A18' end
} >wide.q
sed '/^given seed /d' wide.q >slim.q
solve slim
solve wide
cmp wide.p slim.p
test "$(awk '/^term / {print NF-1}' wide.p)" = 81
# Even when both proofs fit the verifier, prefer fewer nodes over fewer levels.
sed 's/^goal @A18/goal @A6/; s/^given ender P @B39 @A18/given ender P @B39 @A6/' wide.q >short.q
solve short
cmp short.p slim.p

printf '%s\n' 'horos1 question' 'symbol X T' 'symbol Y T' \
    'given f P @X @Y' 'given g P @Y @X' 'goal @Y' end >cycle.q
pending cycle
sed '/^goal/i\
given start @X
' cycle.q >started.q
solve started
grep -q '^used assumption start$' log
echo 'Horos search: 64 shared-witness questions, withdrawal, scope, function identity, output, cost and cycle checks passed'
