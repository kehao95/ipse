#!/bin/sh
set -eu
bin=$(cd "${1:?supply build directory}" && pwd)
work=$(mktemp -d /tmp/ipse-short.XXXXXXXX)
echo "work=$work"
cd "$work"

# Every observed layer must match the independent grammar cardinality.
# The result must include every accepted term, even after a first hit.
observe() {
    q=$1
    n=$2
    printf 'ipse1 question\n%s\nend\n' "$3" >"$q.terms"
    "$bin/ipse-l2" "$q.terms" "$q" --through "$n" >"$q.log"
    echo "$q"
    cat "$q.log"
    : >"$q.answers"
    for p in "$q"/*.ipse; do
        [ -f "$p" ] || continue
        "$bin/ipse" check "$q.terms" "$p" --save "$p.bundle" >/dev/null
        "$bin/ipse" replay "$q.terms" "$p.bundle" >/dev/null
        sed -n 's/^term //p' "$p" >> "$q.answers"
    done
    LC_ALL=C sort "$q.answers" >"$q.sorted"
    printf '%s' "$4" > expected
    diff -u expected "$q.sorted"
}

simple='symbol A T
symbol B T
given a @A
given f P @A @B'
observe application 1 "$simple
goal @B" 'A @f @a
'
observe other 1 "$simple
goal @A" '@a
'
observe no_argument 1 'symbol A T
symbol B T
given f P @A @B
goal @B' ''
grep -qx 'open through=1' no_argument.log
observe alternatives 1 "$simple
given g P @A @B
goal @B" 'A @f @a
A @g @a
'
observe twice 2 'symbol A T
symbol B T
given a @A
given pair P @A P @A @B
goal @B' 'A A @pair @a @a
'
observe chain 2 "$simple
symbol C T
given g P @B @C
goal @C" 'A @g A @f @a
'
observe cycle 2 'symbol A T
symbol B T
given f P @A @B
given g P @B @A
goal @A' ''
observe identity 1 'symbol A T
goal P @A @A' 'L @A #0
'
observe locals 1 'symbol A T
local @A
goal P @A @A' 'L @A #0
L @A #1
'
observe dependent 1 'symbol A T
symbol F P @A T
given a @A
given b @A
given f P @A A @F #0
goal A @F @a' 'A @f @a
'
observe later 1 'symbol A T
given a @A
given f P @A @A
goal @A' '@a
A @f @a
'
# Three structural constructors already give almost half a million terms.
# Keep this example available without charging the default regression.
if [ "${2-}" = "--compose" ]; then
observe compose 3 'symbol A T
symbol B T
symbol C T
given f P @A @B
given g P @B @C
goal P @A @C' 'L @A A @g A @f #0
'
    grep -qx 'layer=3 candidates=482629 answers=1 total=1' compose.log
fi
for name in application other twice cycle; do
    grep -q '^layer=0 candidates=6 ' "$name.log"
    grep -q '^layer=1 candidates=120 ' "$name.log"
done
grep -qx 'layer=2 candidates=11248 answers=1 total=1' chain.log
grep -qx 'layer=1 candidates=56 answers=2 total=2' locals.log
grep -qx 'layer=1 candidates=33 answers=1 total=1' identity.log
grep -qx 'layer=2 candidates=5052 answers=0 total=0' cycle.log
grep -qx 'layer=2 candidates=5052 answers=1 total=1' twice.log
echo 'all small layers replayed'
