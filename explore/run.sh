#!/bin/sh
# H4 research run. Keep the normal build and regression suite independent.
set -eu
export LC_ALL=C
cd "$(dirname "$0")/.."
src=$(pwd)
d=$(mktemp -d /tmp/horos-h4-run.XXXXXXXX)
echo "work=$d"
sh build.sh "$d/bin"
for tool in explore control; do
    "${CXX:-c++}" -std=c++20 -pedantic -Wall -Wextra -Werror ${CXXFLAGS:--O2} \
        -I. -Icore "explore/$tool.cpp" "$d/bin/record.o" "$d/bin/kernel.o" -o "$d/bin/$tool"
done
cd "$d"
v=$d/bin/horos
x=$d/bin/explore
bin/examples in > examples
(cd in && shasum -a 256 -c "$src/tests/questions.sha256" >/dev/null)
a=in/observation-bits
b=in/observation-square
"$v" check "$a.question" "$a.proof" --save source.bundle > source.log
"$x" flatten source.bundle first.flat
"$v" replay "$a.question" first.flat > raw-first.log
mkdir discovery
cp first.flat discovery/
(cd discovery && "$x" extract first.flat library)
lib=discovery/library
# Freeze the candidate order before handing anything to the recipient.
(cd "$lib" && shasum -a 256 manifest.tsv *.module) > sealed
test "$(wc -l < "$lib/catalog")" -eq 32
sh "$src/explore/controls.sh" "$x" "$d/source.bundle" "$d/$lib" "$d/controls"

# The H3 hand-written lemma is needed only to prepare the existing second
# proof. The matcher receives neither that module nor the old proof site.
"$v" export "$a.question" source.bundle HorosGap manual.module > export.log
"$v" check "$b.question" "$b.proof" --use manual.module --save second.bundle > target.log
"$x" flatten second.bundle second.flat
"$v" replay "$b.question" second.flat > raw-second.log
for flat in first.flat second.flat; do
    awk '$1=="goal" {g=1} g && $1=="def" {exit 1}' "$flat"
    if grep -q HorosGap "$flat"; then exit 1; fi
done
mkdir -p receiver/library
cp second.flat receiver/
cp "$lib"/manifest.tsv "$lib"/*.module receiver/library/
(cd receiver/library && shasum -a 256 -c ../../sealed >/dev/null)
(cd receiver && "$x" reuse second.flat library results)
(cd "$lib" && shasum -a 256 -c ../../sealed >/dev/null)

# Recheck every retained reconstruction from the independent question.
# Also re-expand in a different process and compare the entire proof.
replay_all() {
    for file in "$1"/*.bundle; do
        id=$(basename "$file" .bundle)
        "$v" replay "$2.question" "$file" > "$file.log"
        grep -qx "used definition $id" "$file.log"
        "$x" flatten "$file" restored >/dev/null
        cmp "$3" restored
    done
}
replay_all "$lib" "$a" first.flat
replay_all receiver/results "$b" second.flat
test "$(wc -l < receiver/results/matches.tsv)" -eq 5
cat receiver/results/matches.tsv
# Only the evaluator looks at the old hand-written definition or its name.
first=$(head -1 receiver/results/matches.tsv | cut -f1)
sed "s/^def $first /def HorosGap /" "$lib/$first.module" > matched
cmp manual.module matched
echo "recovered=$first"
head -1 raw-second.log
head -1 "receiver/results/$first.bundle.log"
wc -c second.flat "receiver/results/$first.bundle"

# A different domain. The third proof has the same goal as the second
# but uses a different composition of the rules.
bin/control graph
for name in source other different; do
    "$v" replay "graph/$name.question" "graph/$name.bundle" > "graph/$name.log"
done
"$x" extract graph/source.bundle graph/lib
"$x" reuse graph/other.bundle graph/lib graph/match
"$x" reuse graph/different.bundle graph/lib graph/miss
test "$(wc -l < graph/match/matches.tsv)" -eq 1
test ! -s graph/miss/matches.tsv
replay_all graph/lib graph/source graph/source.bundle
replay_all graph/match graph/other graph/other.bundle

# The given 'a' occurs only in the type of h. It must not make k(h)
# qualify as a two-rule fragment.
cat > annotations.bundle <<'END'
horos1 bundle
symbol D T
symbol C T
symbol P P @D T
given a @D
given k P A @P @a @C
local A @P @a
goal @C
term A @k #0
end
END
"$x" extract annotations.bundle annotations
test ! -s annotations/catalog
echo 'H4 source, transfer, renaming, recutting and graph controls passed'
