#!/bin/sh
set -eu
out=${1:?usage: sh build.sh OUTPUT_DIR}
mkdir -p "$out"
out=$(cd "$out" && pwd)
cd "$(dirname "$0")"
compile() {
    "${CXX:-c++}" -std=c++20 -Wall -Wextra -Werror -pedantic -I. -Icore -Iexamples ${CXXFLAGS:--O2} "$@"
}
compile -c core/kernel.cpp -o "$out/kernel.o"
compile -c record.cpp -o "$out/record.o"
compile main.cpp "$out/kernel.o" "$out/record.o" -o "$out/ipse"
if [ "${2-}" = --verifier-only ]; then exit 0; fi
compile l2/layers.cpp "$out/kernel.o" "$out/record.o" -o "$out/ipse-l2"
if [ "${2-}" = --l2 ]; then exit 0; fi
compile explore/network.cpp "$out/kernel.o" -o "$out/network"
if [ "${2-}" = --network-only ]; then exit 0; fi
compile explore/prove.cpp "$out/kernel.o" "$out/record.o" -o "$out/prove"
if [ "${2-}" = --search ]; then exit 0; fi
compile -c live/store.cpp -o "$out/store.o"
compile -c live/terms.cpp -o "$out/terms.o"
compile live/main.cpp live/search.cpp live/growth.cpp live/method.cpp live/theory.cpp explore/distill.cpp "$out/terms.o" "$out/store.o" "$out/kernel.o" "$out/record.o" -pthread -lsqlite3 -o "$out/ipse-live"
if [ "${2-}" = --live ]; then exit 0; fi
compile tests/live_terms.cpp "$out/terms.o" "$out/kernel.o" "$out/record.o" -o "$out/live-terms"
compile tests/live_store.cpp "$out/store.o" -pthread -lsqlite3 -o "$out/live-store"
compile tests/rules.cpp "$out/kernel.o" -o "$out/rules"
compile examples/emit.cpp examples/spec.cpp examples/transfer.cpp "$out/record.o" "$out/kernel.o" -o "$out/examples"
compile tests/record.cpp "$out/record.o" "$out/kernel.o" -o "$out/records"
