#!/bin/sh
# The four inputs were sealed before the first run. After opening, they are
# regression tests. Never train on an earlier case in this batch.
set -eu
base=$(cd "${1:?usage: sh transfer.sh BOOTSTRAP_WORK}" && pwd -P)
src=$(cd "$(dirname "$0")" && pwd -P)
net=$base/evidence/network.horos
out=$(mktemp -d /tmp/horos-transfer.XXXXXXXX)
echo "results=$out"
unset HOROS_SNAPSHOT
for id in A B C D; do
    for policy in none roots parts all; do
        log=$out/$id-$policy
        rc=0
        HOROS_POLICY="$policy" sh "$src/grow.sh" "$base" "$net" "$src/cases/$id.lean" >"$log" 2>&1 || rc=$?
        trap 'cat "$log" >&2' EXIT
        case "$id/$policy" in
            B/*|A/all|A/parts|C/all|C/parts)
                test "$rc" = 0
                grep -q '^horos ' "$log"
                printf '%s %s ' "$id" "$policy"
                grep '^horos ' "$log"
                if [ "$policy" = all ]; then
                    branch=$(sed -n '1s/^branch=//p' "$log")
                    HOROS_SNAPSHOT=$branch/network.horos HOROS_POLICY=all \
                        sh "$src/grow.sh" "$base" "$net" "$src/cases/$id.lean" >"$log.replay"
                fi
                ;;
            *)
                test "$rc" = 1
                test "$(grep -c 'error:' "$log")" -eq 1
                grep -Eq '^Query[.]lean:[0-9]+:[0-9]+: error: Horos search failed: unresolved search ' "$log"
                grep -q '^structure accepted .* open=1 ' "$log"
                echo "$id $policy unresolved"
                ;;
        esac
        trap - EXIT
    done
done
# The fourth candidate changes who owns a premise. Prove its negation
# separately, after all trials. A failed search never supplies that proof.
root=$(cd "$src/.." && pwd -P)
. "$root/theory/env.sh"
export LEAN_PATH="$base/pass-0:$base/support$libs"
lean -DwarningAsError=true "$src/cases/Counterexample.lean"
echo 'Independent Lean counterexample to D checked.'
