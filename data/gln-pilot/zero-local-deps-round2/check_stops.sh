#!/bin/sh
set -eu
repo="$1"
cli="$2"
q="$repo/examples/distill/next.q"
out=$(mktemp -d)
"${cli}" add "$out/active.ipse" next "$q"
"${cli}" run "$out/active.ipse" --steps 0
"${cli}" run "$out/active.ipse" --bytes 1
"${cli}" run "$out/active.ipse" --ms 1
"${cli}" run "$out/active.ipse" --steps 100 --until next
"${cli}" add "$out/no-rules.ipse" untreated "$q" --defer f,g
"${cli}" run "$out/no-rules.ipse" --steps 100
