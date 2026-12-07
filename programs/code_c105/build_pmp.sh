#!/bin/bash
# REDACTED_NAME: builds libpmp.so (pmp.cc + PyMatching 2.4.0's stim-free sparse_blossom sources) one file at a time.
#   build_pmp.sh SRCROOT OUTDIR      SRCROOT = the extracted sdist (pymatching-2.4.0), OUTDIR = a new directory
# Flags as PyMatching's CMakeLists for x86_64 (-O3 -mno-avx2, C++20) plus -fPIC; g++ output goes to OUTDIR/build.log.
# Writes OUTDIR/libpmp.so and OUTDIR/BUILD.txt (compiler version, flags, sha256 of every source and of the library).
set -u
S=$1/src
O=$2
[ -d "$S/pymatching/sparse_blossom" ] || { echo "no sources under $S" >&2; exit 2; }
[ -e "$O" ] && { echo "$O exists" >&2; exit 2; }
mkdir -p "$O/obj" || exit 2
H=$(cd "$(dirname "$0")" && pwd)
FLAGS="-O3 -mno-avx2 -std=c++20 -fPIC"
SB=pymatching/sparse_blossom
SRCS="$SB/flooder/graph.cc $SB/flooder/detector_node.cc $SB/flooder_matcher_interop/compressed_edge.cc
  $SB/flooder/graph_fill_region.cc $SB/flooder/match.cc $SB/flooder/graph_flooder.cc $SB/matcher/alternating_tree.cc
  $SB/matcher/mwpm.cc $SB/flooder_matcher_interop/region_edge.cc $SB/flooder_matcher_interop/mwpm_event.cc
  $SB/tracker/flood_check_event.cc $SB/search/search_graph.cc $SB/search/search_detector_node.cc
  $SB/search/search_flooder.cc"
objs=""
i=0
for f in $SRCS; do
  i=$((i + 1))
  g++ $FLAGS -I"$S" -c "$S/$f" -o "$O/obj/$i.o" >> "$O/build.log" 2>&1 || { echo "compile failed: $f" >&2; exit 3; }
  objs="$objs $O/obj/$i.o"
done
g++ $FLAGS -I"$S" -c "$H/pmp.cc" -o "$O/obj/pmp.o" >> "$O/build.log" 2>&1 || { echo "compile failed: pmp.cc" >&2; exit 3; }
g++ -shared -fPIC -o "$O/libpmp.so.new" $objs "$O/obj/pmp.o" >> "$O/build.log" 2>&1 || { echo "link failed" >&2; exit 4; }
mv "$O/libpmp.so.new" "$O/libpmp.so" || exit 4
{ g++ --version | head -1
  echo "flags: $FLAGS; link: g++ -shared -fPIC"
  (cd "$S" && sha256sum $SRCS)
  (cd "$H" && sha256sum pmp.cc build_pmp.sh)
  (cd "$O" && sha256sum libpmp.so); } > "$O/BUILD.txt"
echo "built $O/libpmp.so"
