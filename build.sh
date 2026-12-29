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
compile main.cpp "$out/kernel.o" "$out/record.o" -o "$out/horos"
if [ "${2-}" = --verifier-only ]; then exit 0; fi
compile explore/network.cpp "$out/kernel.o" -o "$out/network"
if [ "${2-}" = --network-only ]; then exit 0; fi
compile explore/prove.cpp "$out/kernel.o" "$out/record.o" -o "$out/prove"
if [ "${2-}" = --search ]; then exit 0; fi
compile tests/rules.cpp "$out/kernel.o" -o "$out/rules"
compile examples/emit.cpp examples/spec.cpp examples/transfer.cpp "$out/record.o" "$out/kernel.o" -o "$out/examples"
compile tests/record.cpp "$out/record.o" "$out/kernel.o" -o "$out/records"
