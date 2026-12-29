#!/bin/sh
# Produce once without the target, then ask it in fresh processes. All arms
# use identical Lean declarations, the same solver and its default budget.
set -eu
work=$(cd "${1:?usage: sh controls.sh WORK}" && pwd -P)
out=$(mktemp -d "$work/controls.XXXXXX")
export HOROS_BIN="$work/bin" HOROS_REPLAY=0
check() { lean -DElab.async=false -DwarningAsError=true "$@"; }
prepare() (
    mkdir "$out/$1"
    cd "$out/$1"
    export HOROS_POLICY=none HOROS_OUT="$PWD" HOROS_NET="$PWD/network.horos"
    # Keep namespace and variable declarations around the withheld theorem.
    # Convert docstrings to comments so removing it leaves no dangling doc.
    awk -v goal="$2" '
        BEGIN { print "import Seed" > "Query.lean" }
        $1 == "theorem" && $2 == goal { take = 1; found++ }
        take || /^(namespace|end|variable) / { print > "Query.lean" }
        !take { sub(/^\/--/, "/- "); print }
        take && / := by horos_prove/ { take = 0 }
        END { if (found != 1 || take) exit 1 }
    ' "$work/template/$1.lean" > Seed.lean
    check -o Seed.olean Seed.lean >seed.log 2>&1 || { cat seed.log; exit 1; }
    "$HOROS_BIN/network" "$HOROS_NET" >summary
    grep -q ' open=0 .* used_refs=0 ' summary
    if grep -Fq "\"$target\"" "$HOROS_NET"; then echo "target in seed" >&2; exit 1; fi
    rule=$(printf '%s\n' "$3" | sed 's/\./[.]/g')
    sed "s/ := by horos_prove $rule/ := by horos_prove/" Query.lean > Withheld.lean
    if cmp -s Query.lean Withheld.lean; then echo "missing rule $3" >&2; exit 1; fi
)

trial() (
    cd "$out/$1"
    export LEAN_PATH="$PWD:$LEAN_PATH" HOROS_POLICY="$2"
    dir="$PWD/$2-$3"
    mkdir "$dir"
    export HOROS_OUT="$dir" HOROS_NET="$dir/network.horos"
    cp network.horos "$HOROS_NET"
    rc=0
    check "$3.lean" > "$dir/log" 2>&1 || rc=$?
    "$HOROS_BIN/network" "$HOROS_NET" > "$dir/summary"
    cd "$dir"
    trap 'cat log summary >&2' EXIT
    awk -v key="\"$target\"" '$1 == "slice" && $3 == key { n++ } END { if (n != 1) exit 1 }' network.horos
    case "$4" in
        open)
            test "$rc" = 1
            grep -Fq 'unresolved search' log
            test "$(grep -c 'error:' log)" -eq 1
            grep -q ' open=1 ' summary
            test ! -e "$target.bundle"
            ;;
        *)
            test "$rc" = 0
            test -s "$target.bundle"
            grep -q ' open=0 ' summary
            if [ "$4" = reused ]; then
                grep -Eq ' nonroot_refs=[1-9][0-9]* ' summary
            else
                grep -q ' nonroot_refs=0 ' summary
            fi
            awk -v name="$target" '$1=="horos" && $2==name {sub(/^term_tokens=/,"",$NF); print $NF}' log >size
            grep -Eq '^[0-9]+$' size
            ;;
    esac
    trap - EXIT
    printf '%s %s %s %s ' "$target" "$2" "$3" "$4"
    if test -s size; then printf 'term_tokens=%s ' "$(cat size)"; fi
    grep -Eo 'nonroot_refs=[0-9]+' summary
)

target=Horos.Discovery.shortcut
prepare Discovery shortcut Offers.apply
trial Discovery none Query fresh
trial Discovery roots Query fresh
trial Discovery all Query reused
test "$(cat "$out/Discovery/all-Query/size")" -lt "$(cat "$out/Discovery/none-Query/size")"
test "$(cat "$out/Discovery/all-Query/size")" -lt "$(cat "$out/Discovery/roots-Query/size")"
trial Discovery roots Withheld open
trial Discovery parts Withheld reused

target=Horos.History.System.refineAt_preserves
prepare History refineAt_preserves Prod.ext
grep -q ' := by horos_prove Same.step$' "$out/History/Withheld.lean"
trial History roots Withheld open
trial History parts Withheld reused

# A well-formed graph alone cannot authenticate a domain proof. Keep all
# identifiers and edges but claim False with True.intro in an export.
(
    cd "$out/Discovery"
    export LEAN_PATH="$PWD:$LEAN_PATH" HOROS_POLICY=all
    export HOROS_OUT="$out/forged" HOROS_NET="$out/forged/network.horos"
    mkdir "$HOROS_OUT"
    awk '/^export / && !changed {
        print "export",$2,"[\"lean4\",[\"c\",[null,\"False\"],[]],[\"c\",[[null,\"True\"],\"intro\"],[]],\"forged\"]"
        changed=1; next
    } {print}' network.horos > "$HOROS_NET"
    "$HOROS_BIN/network" "$HOROS_NET" > "$HOROS_OUT/shape"
    if check Query.lean > "$HOROS_OUT/log" 2>&1; then exit 1; fi
    grep -q 'rejected by Lean kernel' "$HOROS_OUT/log" || { cat "$HOROS_OUT/log"; exit 1; }
    echo 'Forged domain proof rejected.'
)
