#!/bin/sh
# Compile Series from a temporary copy with the two witness proofs withheld.
# The caller supplies LEAN_PATH, including the directory with the dependencies.
set -eu
src=$(cd "$(dirname "$0")" && pwd -P)
cd "${1:?usage: sh observe.sh WORK}"
case "$(pwd -P)" in
    /tmp/*|/private/tmp/*) ;;
    *) echo 'Use an isolated work directory in /tmp.' >&2; exit 2 ;;
esac
test -f Series.lean && test ! -L Series.lean || exit 2
mkdir -p probe
if [ "${2:-}" = --prepare ]; then
    # Preserve the two goal declarations byte for byte. Do not pass the old
    # proof bodies to Lean, or any Lean source to the witness generator.
    awk -v fragment="$src/Observe.lean" '
        BEGIN { print "import Lean" }
        /^theorem first_letter .* := by$/ {
            if (++first != 1) exit 1
            while ((getline line < fragment) > 0) print line
            close(fragment)
            print; print "  exact primary.1 a"; skip = 1; next
        }
        /^def afterZero / { skip = 0 }
        /^theorem next_letter .* := by$/ {
            if (++second != 1) exit 1
            print; print "  exact primary.2 a"; skip = 2; next
        }
        /^def grown / { skip = 0 }
        !skip
        END { if (first != 1 || second != 1 || skip) exit 1 }
    ' Series.lean >probe/alternative
    mv probe/alternative Series.lean
    exit 0
fi
if [ "${HOROS_REPLAY:-0}" = 1 ]; then
    cp "$HOROS_OUT/010" "$HOROS_OUT/011" probe/
else
    "${CXX:-c++}" -std=c++20 -Wall -Wextra -Werror -pedantic ${CXXFLAGS:--O2} \
        "$src/observe.cpp" -o probe/observe
    for pat in 010 011; do
        echo "observing $pat"
        probe/observe "$pat" 5 4 "probe/$pat"
        cat "probe/$pat"
    done
    if [ -n "${HOROS_OUT:-}" ]; then cp probe/010 probe/011 "$HOROS_OUT/"; fi
fi

# Keep the claimed direction unchanged. A fake pair with identical histories
# must fail even if the remaining general reasoning is valid.
if [ "${HOROS_REPLAY:-0}" = 0 ]; then
    cp probe/010 probe/original
    awk 'NR == 1 { $3 = $2 } { print }' probe/original >probe/010
    if lean -DwarningAsError=true Series.lean >probe/tamper.log 2>&1; then
        echo 'accepted a false observation witness' >&2
        exit 1
    fi
    grep -F 'decide' probe/tamper.log >/dev/null || { cat probe/tamper.log; exit 1; }
    mv probe/original probe/010
fi
lean -DwarningAsError=true -o Series.olean Series.lean
echo 'Reproved Series first_letter and next_letter and checked the alternate pattern.'
