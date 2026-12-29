#!/bin/sh
# Compare two independent perturbations of the closed H3 source certificate.
set -eu
export LC_ALL=C
test "$#" -eq 4 || { echo "usage: $0 EXPLORER SOURCE.bundle BASELINE WORK" >&2; exit 2; }
explorer=$1 source_bundle=$2 baseline=$3 work=$4
mkdir -p "$work"
test -s "$baseline/catalog"
test -s "$baseline/manifest.tsv"
cut -f1,2 "$baseline/manifest.tsv" > "$work/ranks"
"$explorer" flatten "$source_bundle" "$work/base.flat"
test -s "$work/base.flat"

# Inline every post-goal definition, then name just the whole proof. Slots in
# a closed definition start at zero, so shift them by its insertion depth.
# A negative shift only scans past a declaration type in the prefix grammar.
awk '
function walk(i, depth, shift,    x) {
    x = tok[i++]
    if (shift >= 0) {
        if (x in body) walk(body[x], depth, depth)
        else if (x ~ /^#/) printf " #%d", shift + substr(x, 2)
        else printf " %s", x
    }
    if (x == "A" || x == "L" || x == "P") {
        i = walk(i, depth, shift)
        i = walk(i, depth + (x != "A"), shift)
    }
    return i
}
$1 == "local" { exit 1 }
$1 == "goal" { goal = substr($0, 5) }
goal && $1 == "def" {
    start = n + 1
    for (i = 3; i <= NF; ++i) tok[++n] = $i
    body["@" $2] = walk(start, 0, -1)
    next
}
$1 == "term" {
    if (!goal || !n) exit 1
    start = n + 1
    for (i = 2; i <= NF; ++i) tok[++n] = $i
    # Add a beta redex at the root to catch a delta-only flattener.
    printf "def Recut%s A L%s #0", goal, goal
    if (walk(start, 0, 0) != n + 1) exit 1
    print "\nterm @Recut"
    next
}
{ print }
' "$source_bundle" > "$work/recut.bundle"
"$explorer" flatten "$work/recut.bundle" "$work/recut.flat"
cmp "$work/base.flat" "$work/recut.flat"
"$explorer" extract "$work/recut.flat" "$work/recut"
cmp "$baseline/catalog" "$work/recut/catalog"

# Rename declarations and their references in first-occurrence order. Only
# newly generated candidate IDs may be absent from the inverse table.
rename_globals() {
    awk -v table="$work/names" -v inverse="$1" '
    BEGIN { if (inverse) while ((getline < table) > 0) names[$1] = $2 }
    function mapped(x) {
        if (x in names) return names[x]
        if (inverse) {
            if (x ~ /^H4_[1-9][0-9]*$/) return x
            exit 1
        }
        names[x] = sprintf("G%06d", ++count)
        print names[x], x > table
        return names[x]
    }
    {
        if ($1 == "symbol" || $1 == "given" || $1 == "def") $2 = mapped($2)
        for (i = 1; i <= NF; ++i)
            if ($i ~ /^@/) $i = "@" mapped(substr($i, 2))
        print
    }' "$2"
}
rename_globals 0 "$source_bundle" > "$work/blind.bundle"
"$explorer" flatten "$work/blind.bundle" "$work/blind.flat"
rename_globals 1 "$work/blind.flat" > "$work/restored.flat"
cmp "$work/base.flat" "$work/restored.flat"
"$explorer" extract "$work/blind.flat" "$work/blind"
rename_globals 1 "$work/blind/catalog" > "$work/restored.catalog"
cmp "$baseline/catalog" "$work/restored.catalog"
for variant in recut blind; do
    cut -f1,2 "$work/$variant/manifest.tsv" > "$work/$variant.ranks"
    cmp "$work/ranks" "$work/$variant.ranks"
done
echo 'H4 recutting and global renaming preserved the flat proof, catalog and scores'
