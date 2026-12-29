#!/bin/sh
set -eu
report=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=${IPSE_REPO:-$(git -C "$report" rev-parse --show-toplevel)}
: "${GLN_LEAN_PATH:?set GLN_LEAN_PATH to the pinned gln Mathlib cache and dependencies}"
GLN_CHECKOUT=${GLN_CHECKOUT:-"$root/data/gln"}
GLN_CHECKOUT=$(CDPATH='' cd -- "$GLN_CHECKOUT" && pwd -P)
export GLN_LEAN_PATH GLN_CHECKOUT
work=$(mktemp -d "${TMPDIR:-/tmp}/gln-ipse-replay.XXXXXX")
printf 'work=%s\n' "$work"
sh "$root/build.sh" "$work/bin" --live
mkdir "$work/bridge"
cp "$report/"Probe.lean "$root/bootstrap/"Portable.lean "$root/bootstrap/"Ledger.lean "$root/bootstrap/"GenerateProof.lean "$work/bridge/"
# Expose the existing helper only in this isolated copy.
sed 's/^private def solve (g/def solve (g/' "$root/bootstrap/Bridge.lean" > "$work/bridge/Bridge.lean"
{
  printf 'import Portable\n'
  sed -n '/^open Lean Meta/,/^run_meta do/{ /^run_meta do/!p; }' \
    "$root/data/gln-pilot/single-proof/SingleProof.lean" |
    sed 's/maxHeartbeats 4000000/maxHeartbeats 12000000/; /logInfo m!.*ppExpr candidate/d'
  cat "$report/Share.tail"
} > "$work/bridge/Share.lean"
(
  cd "$work/bridge"
  LEAN_PATH="$work/bridge:$GLN_LEAN_PATH"
  export LEAN_PATH
  for module in Portable Ledger GenerateProof Bridge Probe Share; do
    lean +leanprover/lean4:v4.34.1 -o "$module.olean" "$module.lean"
  done
)
cp "$report/"run.py "$report/"factor.py "$report/"exclusion.py "$work/"
python3 -B "$work/run.py" "$root" > "$work/batch.log"
cat "$work/batch.log"
python3 -B "$work/factor.py" "$root" > "$work/factor.log"
cat "$work/factor.log"
LEAN_PATH="$work/trials-report/MultisetPairs:$GLN_LEAN_PATH" \
  python3 -B "$work/exclusion.py" > "$work/exclusion.log"
python3 "$root/data/gln-pilot/distill_slices.py" "$GLN_CHECKOUT" "$work/bin" "$work/high" --directed > "$work/high.log"
lean +leanprover/lean4:v4.34.1 -DwarningAsError=true "$work/high/Replay.lean" >> "$work/high.log"
