#!/bin/sh
set -eu
network=${1:?absolute path to network}
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d /tmp/horos-network.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
cd "$work"

expect() {
    rc=0
    "$network" "$2" >log 2>&1 || rc=$?
    if [ "$rc" -ne "$1" ]; then
        echo "$2: expected $1, got $rc" >&2
        cat log >&2
        exit 1
    fi
}
# Slice identity is positional. The second tree uses the same nonroot import
# twice. Its other import and the open slice's import remain candidates.
cp "$here/../examples/network.horos" ok.horos
expect 0 ok.horos
grep -q 'slices=4 closed=3 open=1 exports=3 candidate_refs=4 selected_refs=2 used_refs=3 nonroot_refs=2' log
grep -q 'rules=assumed payload=opaque instantiation=unchecked' log
grep -q ' data=0$' log
# Data may repeat anywhere outside slices, without shifting source indices.
awk '{print} NR==1 {print "data 重名 [1, 2]"} /^end$/ {print "data 重名 another value"}' ok.horos >with-data
expect 0 with-data
grep -q 'slices=4 .* used_refs=3 nonroot_refs=2 .* data=5$' log
printf 'horos1 network\ndata only payload\n' >data-only
expect 1 data-only
# Payload consistency is deliberately outside this check.
sed 's/"fact"/"changed"/' ok.horos >opaque
expect 0 opaque

reject() {
    sed "$1" ok.horos >bad
    expect 1 bad
}
reject 's/tree 0 2 1/tree 0 1 2/'       # ordered arguments
reject 's/tree 0 2 1/tree 1/'           # wrong root
reject 's/tree 0 2 1/tree 0 2/'         # missing argument
reject 's/tree 1 0 0/tree 1 0 0 1/'     # extra token
reject 's/tree 1 0 0/tree 1 0 9/'       # invalid edge
reject 's/edge 1 0 - "unused"/edge 3 0 - "unused"/'
reject 's/edge 0 2 1 2/edge 0 2 1 3/'
reject 's/0\/2/2\/0/'                   # forward link
reject 's/0\/2/1\/1/'                   # self link
reject 's/0\/2/0\/1/'                   # used but not exported
reject 's/0\/0/0\/1/'                   # unused candidates must resolve too
reject 's/0\/2/0\/2\/0/'
reject 's/export 2/export 0/'           # duplicate
reject 's/export 2/export 3/'           # not in tree
reject '/^open$/a\
export 0 "invalid"'
reject '/^open$/a\
data forbidden inside'
reject '1a\
data  missing-name'
reject '1a\
data missing-payload'
{ cat ok.horos; printf 'data x\ty payload\n'; } >bad-name
expect 1 bad-name
reject 's/^slice 3/slice 0/'
reject 's/^slice 3/slice -3/'
reject 's/node "left"/node /'
reject 's/edge 1 0 - "other"/edge 1 0 - /'
reject 's/export 2 "part"/export 2 /'
reject 's/ 重名$//'
{ cat ok.horos; echo; } >trailing
expect 1 trailing
printf 'horos1 network\nslice 1 \300\200\n' >badutf
expect 1 badutf
printf 'horos1 network\nslice 100000000 huge\n' >huge
expect 2 huge
sed '$d' ok.horos >truncated
expect 2 truncated
expect 2 missing
echo 'Horos network: ordered, shared and open slices, cross-slice publication and negative controls passed'
