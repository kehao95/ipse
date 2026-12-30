#!/bin/sh
set -eu
bin=$(cd "${1:?supply build directory}" && pwd)
work=$(mktemp -d /tmp/ipse-short.XXXXXXXX)
echo "work=$work"
cd "$work"

# All answers from the original scoped-grammar controls must still be
# delivered, and the local network must retain their premises and alternatives.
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
observe compose 3 'symbol A T
symbol B T
symbol C T
given f P @A @B
given g P @B @C
goal P @A @C' 'L @A A @g A @f #0
'
# Equal types do not erase alternative derivations. Changing only the goal
# changes the proof files, while the complete network is identical.
cmp application/network.tsv other/network.tsv
awk -F '\t' '
    $1 == "fact" && $3 == 0 {
        if ($8 == "@a" && $9 == "@A") a = $2
        if ($8 == "@f" && $9 == "P @A @B") f = $2
        if ($8 == "@g" && $9 == "P @B @C") g = $2
        if ($8 == "A @f @a" && $9 == "@B" && $5 == "app" && $6 == f && $7 == a) b = $2
        if (b != "" && $8 == "A @g A @f @a" && $9 == "@C" && $6 == g && $7 == b) ok = 1
    }
    END { exit !ok }
' chain/network.tsv
awk -F '\t' '
    $1 == "fact" && $3 == 0 && $8 == "@f" { f = $2 }
    $1 == "need" && $2 == f && $3 == "app" && $4 == "@A" { waiting = 1 }
    $1 == "fact" && $3 == 0 && $5 == "app" && $6 == f { matched = 1 }
    END { exit !(waiting && !matched) }
' no_argument/network.tsv
awk -F '\t' '
    $1 == "fact" && $3 == 0 && $8 == "@a" { a = $2 }
    $1 == "fact" && $3 == 0 && $8 == "A @pair @a" && $7 == a { partial = $2 }
    $1 == "fact" && $3 == 0 && $8 == "A A @pair @a @a" && $6 == partial && $7 == a { ok = 1 }
    END { exit !ok }
' twice/network.tsv

# Both the function head and the argument type require kernel conversion.
observe conversion 1 'symbol A T
symbol B T
def Alias T @A
def Fn T P @Alias @B
given a @A
given f @Fn
goal @B' 'A @f @a
'
observe beta 1 'symbol A T
symbol B T
given a @A
given f P A L @A @A @a @B
goal @B' 'A @f @a
'

# The goal is checked as written. A synthetic identity around it would
# add one level and reject this otherwise valid question at the depth limit.
awk 'BEGIN {
    print "ipse1 question"
    print "symbol A T"
    printf "goal "
    for (i = 0; i < 255; ++i) printf "P @A "
    print "@A\nend"
}' > depth.terms
"$bin/ipse-l2" depth.terms depth --through 0 >depth.log
grep -qx 'open through=0' depth.log

printf 'ipse1 question\nsymbol A T\ngoal T\nend\n' > invalid.terms
if "$bin/ipse-l2" invalid.terms invalid --through 0 >invalid.log 2>&1; then
    echo "invalid goal was accepted" >&2
    exit 1
fi
test ! -e invalid
grep -q '^incomplete: goal:' invalid.log
echo 'all small layers and local joins replayed'

# A published partial application is the next run's input. Only the first
# five facts have been processed when the first process exits.
fifo="$bin/ipse-l2"
"$fifo" twice.terms progress.ipse --steps 5 >first.log
grep -qx 'open cursor=5' first.log
grep -q ' app ' progress.ipse
sed 's/^goal @B$/goal P @A @B/' twice.terms >partial.terms
"$fifo" partial.terms progress.ipse --steps 0 partial >/dev/null
grep -qx 'term A @pair @a' partial/1-0.ipse
"$bin/ipse" check partial.terms partial/1-0.ipse >/dev/null
"$fifo" twice.terms progress.ipse --steps 19 results >second.log
grep -q '^resumed=5 cursor=24 ' second.log
grep -qx 'term A A @pair @a @a' results/2-0.ipse
"$bin/ipse" check twice.terms results/2-0.ipse --save twice.bundle >/dev/null
"$bin/ipse" replay twice.terms twice.bundle >/dev/null
"$fifo" twice.terms once.ipse --steps 24 >/dev/null
cmp progress.ipse once.ipse

# Simulate a stop inside the very last record. No rewriting the prefix.
sed '$d' once.ipse >torn.ipse
printf 'step 23 ' >>torn.ipse
"$fifo" twice.terms torn.ipse --steps 1 >/dev/null
cmp torn.ipse once.ipse

# A goal is only an observer. No new step, no A instance, yet another
# question can take away the conditional construction from this open run.
sed 's/^goal P @A @C$/goal @C/' compose.terms >open.terms
"$fifo" open.terms open.ipse --steps 300 >open.log
grep -qx 'open cursor=300' open.log
cp open.ipse snapshot
"$fifo" compose.terms open.ipse --steps 0 received >received.log
cmp snapshot open.ipse
grep -qx 'term L @A A @g A @f #0' received/3-0.ipse
"$bin/ipse" check compose.terms received/3-0.ipse --save conditional.bundle >/dev/null
"$bin/ipse" replay compose.terms conditional.bundle >/dev/null
if "$bin/ipse" check open.terms received/3-0.ipse >/dev/null 2>&1; then exit 1; fi
"$fifo" compose.terms fresh.ipse --steps 300 >/dev/null
cmp fresh.ipse open.ipse

# Ordered binding is shared with the typed kernel, including on restart.
"$fifo" dependent.terms bindings.ipse --steps 6 >/dev/null
"$fifo" dependent.terms bindings.ipse --steps 0 bound >/dev/null
test "$(grep -h '^term ' bound/*.ipse)" = 'term A @f @a'
"$bin/ipse" check dependent.terms bound/1-0.ipse >/dev/null
"$fifo" cycle.terms cycle.ipse --steps 100 >cycle.log
grep -qx 'open cursor=100' cycle.log

reject_queue() {
    cp "$2" before
    if "$fifo" "$1" "$2" --steps 1 >failure.log 2>&1; then
        echo "accepted invalid queue $2" >&2; exit 1
    fi
    grep -q "$3" failure.log
    cmp before "$2"
}
sed 's/^given a /symbol a /' twice.terms >changed.terms
reject_queue changed.terms once.ipse 'environment mismatch'
sed 's/ app 4 3 / app 4 2 /' once.ipse >bad-app.ipse
reject_queue twice.terms bad-app.ipse 'invalid application'
sed 's/ app 4 3 / app 4 3 app 4 3 /' once.ipse >duplicate.ipse
reject_queue twice.terms duplicate.ipse 'invalid application'
sed 's/ lam 1 / lam 2 /' once.ipse >bad-scope.ipse
reject_queue twice.terms bad-scope.ipse 'step mismatch'
sed 's/^step 1 /step 9 /' once.ipse >bad-cursor.ipse
reject_queue twice.terms bad-cursor.ipse 'cursor mismatch'
cp once.ipse junk.ipse
printf 'forged' >>junk.ipse
reject_queue twice.terms junk.ipse 'invalid queue tail'
echo 'FIFO continuation, retargeting, shared bindings and replay checks passed'
