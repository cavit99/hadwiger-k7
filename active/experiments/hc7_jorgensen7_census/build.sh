#!/bin/sh
set -eu
runtime=$1
cadical=$2
boost=$3
nauty=$4
source=active/experiments/hc7_jorgensen7_census
hunter=active/experiments/hc7_hunter
mkdir -p "$runtime"
clang++ -O3 -march=native -std=c++20 -pthread -Wall -Wextra \
    -I"$cadical/src" -I"$boost" \
    "$source/census.cpp" "$hunter/solver.cpp" "$hunter/planar.cpp" \
    "$cadical/build/libcadical.a" -o "$runtime/census"

# Keep the caller, callback and graph6 writer on the stock geng ABI.
clang -O3 -march=native -DMAXN=WORDSIZE -DWORDSIZE=32 -DPRUNE=census_prune \
    -DSUMMARY=census_summary -I"$nauty" -c "$nauty/geng.c" -o "$runtime/geng.o"
clang++ -O3 -march=native -std=c++20 -Wall -Wextra -DMAXN=WORDSIZE -DWORDSIZE=32 \
    -I"$cadical/src" -I"$nauty" -c "$source/prune.cpp" -o "$runtime/prune.o"
clang++ "$runtime/geng.o" "$runtime/prune.o" "$nauty/gtoolsW.o" \
    "$nauty/nautyW1.o" "$nauty/nautilW1.o" "$nauty/naugraphW1.o" \
    "$nauty/schreierW.o" "$nauty/naurng.o" -o "$runtime/geng-census"
