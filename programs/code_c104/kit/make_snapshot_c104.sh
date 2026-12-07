#!/bin/bash
# Freeze a snapshot of the q = .104 certificate code (REDACTED_NAME's REG_q104 Sec. 2-3 and 5: "the snapshot the kit manifest
# freezes after C-SEED and before the fill"; the margin study's kit/make_snapshot_m103.sh with the certificate's layout):
# every file of the tree TREE (REDACTED_NAME's code_q103mpk2_20261106, 83 files, checked against its manifest TREE.SHA256SUMS,
# kept byte-identical with their relative paths, cert_q/ included), the runner c104_q/ (the RUNNER list below, from
# SRC = REDACTED_NAME/cert104/c104/src; the look program look_c104.py, the merge program merge_c104.py, the analysis program
# an_cert_c104.py and the replay program replay_q.py among them), the
# gate-session kit gatekit/ (from SRC/../gatekit) and the main-side kit tools from this script's own directory
# (-> DEST/kit/) into DEST (must not exist); DEST/SHA256SUMS (relative paths, sorted); every file and directory
# read-only.  The FINAL JSON is built by the frozen copy DEST/kit/make_c104_design.py.
# usage: make_snapshot_c104.sh TREE SRC DEST
set -u
TREE=${1:?tree}; SRC=${2:?src}; DEST=${3:?dest}
KSRC=$(cd "$(dirname "$0")" && pwd)
GSRC=$(cd "$SRC/../gatekit" && pwd) || { echo "no gatekit/ beside $SRC"; exit 5; }
[ -e "$DEST" ] && { echo "$DEST exists: refusing"; exit 5; }
RUNNER="make_c104_jobs.py sched_c104.py c104_launch.sh box_gates_c104.py verify_box_c104.py check_gates_v2.py merge_c104.py
ots_check_c104.py sync_to_box_c104.sh look_c104.py an_cert_c104.py replay_q.py"
GATEKIT="job_gc104.sh drive_gc104.sh sum_gc104.py mk_gate_kit_c104.sh gate_session_c104.sh gate_finish_c104.sh drv_gate_c104.sh"
KIT="make_c104_design.py make_snapshot_c104.sh test_c104_local.sh trun_c104.sh verdict_c104.py draw_seed_c104.py
vsuite_c104.sh v1_battery_c104.sh test_v5r2_c104.py test_look_c104.py"
[ -f "$TREE.SHA256SUMS" ] && (cd "$TREE" && sha256sum -c --quiet "$TREE.SHA256SUMS") || { echo "tree does not match its manifest"; exit 5; }
[ "$(find "$TREE" -type l | wc -l)" = 0 ] || { echo "symlink in the tree"; exit 5; }
[ "$(cd "$TREE" && find . -type f | wc -l)" = "$(wc -l < "$TREE.SHA256SUMS")" ] || { echo "the tree holds files outside its manifest"; exit 5; }
for f in $RUNNER; do [ -f "$SRC/$f" ] || { echo "missing $SRC/$f"; exit 5; }; done
for f in $GATEKIT; do [ -f "$GSRC/$f" ] || { echo "missing $GSRC/$f"; exit 5; }; done
for f in $KIT; do [ -f "$KSRC/$f" ] || { echo "missing $KSRC/$f"; exit 5; }; done
mkdir -p "$DEST" && cp -r "$TREE"/. "$DEST"/ && chmod -R u+w "$DEST" && mkdir -p "$DEST/c104_q" "$DEST/gatekit" "$DEST/kit" || exit 3
for f in $RUNNER; do cp -p "$SRC/$f" "$DEST/c104_q/$f" || exit 3; done
for f in $GATEKIT; do cp -p "$GSRC/$f" "$DEST/gatekit/$f" || exit 3; done
for f in $KIT; do cp -p "$KSRC/$f" "$DEST/kit/$f" || exit 3; done
(cd "$DEST" && find . -type f ! -name SHA256SUMS | sed 's|^\./||' | LC_ALL=C sort | xargs sha256sum > SHA256SUMS) || exit 3
n=$(wc -l < "$DEST/SHA256SUMS"); want=$(( $(wc -l < "$TREE.SHA256SUMS") + $(echo $RUNNER | wc -w) + $(echo $GATEKIT | wc -w) + $(echo $KIT | wc -w) ))
[ "$n" = "$want" ] || { echo "SHA256SUMS has $n entries, want $want"; exit 3; }
(cd "$DEST" && awk '{print $2}' "$TREE.SHA256SUMS" | sed 's|^\./||' | while read -r p; do cmp -s "$TREE/$p" "$p" || { echo "tree file $p differs"; exit 3; }; done) || exit 3
find "$DEST" -type f -exec chmod a-w {} + && find "$DEST" -type d -exec chmod a-w {} + || exit 3
echo "snapshot $DEST: $n files ($(wc -l < "$TREE.SHA256SUMS") tree + runner + gate kit + kit), SHA256SUMS $(sha256sum < "$DEST/SHA256SUMS" | cut -c1-16)"
