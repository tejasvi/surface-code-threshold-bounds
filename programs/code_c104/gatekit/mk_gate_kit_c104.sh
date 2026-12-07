#!/bin/bash
# REDACTED_NAME: build the gate kit of the q = .104 certificate's gate session (REG_q104 Sec. 8: C-G6@L, C-V1K3@L, C-V1F@L,
# C-V6@L; the pilot's and Stage 2's gatekit/mk_gate_kit104.sh, code_s2, with the certificate's files) into OUT (must not
# exist), then OUT.tar:
#   tree/  = REDACTED_NAME/r2m_tree_q103/code_q103mpk2_20261106, checked against its manifest (TREE_SUMS below);
#   btree/ = REDACTED_NAME/cert102/code_q102 (the q = .102 snapshot, code_r2: C-V1F@L's base tree), checked against its SHA256SUMS;
#   REDACTED_NAME's boxcode9 psched_ff.py (REDACTED_SHA) and the core-h guard; this dir's job_gc104.sh, drive_gc104.sh, sum_gc104.py,
#   drv_gate_c104.sh (role C's driver gate);
#   GATE.env (GATE_Q, GATE_L, GATE_S0 and any further NAME=VALUE arguments, e.g. GATE_M1=2 for a TEST).
# Then SHA256SUMS (every file) and the tar.  Refuses symlinks and a manifest mismatch.
# usage: mk_gate_kit_c104.sh OUT Q L S0 [NAME=VALUE ...]
set -u
O=${1:?out}; Q=${2:?q}; L=${3:?L}; S0=${4:?seed0}; shift 4
S=REDACTED_PATH
H=$(cd "$(dirname "$0")" && pwd)
TREE=$S/REDACTED_NAME/r2m_tree_q103/code_q103mpk2_20261106; TREE_SUMS=REDACTED_SHA
BT=$S/REDACTED_NAME/cert102/code_q102; BT_SUMS=REDACTED_SHA
PSF=$S/REDACTED_NAME/boxcode9/psched_ff.py; PSF_SHA=REDACTED_SHA
G=REDACTED_PATH/cc50/rung3/shared_tools/coreh_guard_v2_20261023T0655Z/coreh_guard_v2.py; G_SHA=c2217ca1
[ ! -e "$O" ] && [ ! -e "$O.tar" ] || { echo "$O or $O.tar exists"; exit 3; }
[[ "$Q" =~ ^0\.[0-9]+$ ]] && [[ "$L" =~ ^[0-9]+$ ]] && [[ "$S0" =~ ^[0-9]+$ ]] || { echo "bad Q L S0"; exit 3; }
for kv in "$@"; do [[ "$kv" =~ ^GATE_[A-Z0-9_]+=[0-9.]+$ ]] || { echo "bad setting $kv"; exit 3; }; done
[ "$(sha256sum < $TREE.SHA256SUMS | cut -c1-16)" = $TREE_SUMS ] && [ "$(sha256sum < $BT/SHA256SUMS | cut -c1-8)" = $BT_SUMS ] &&
  [ "$(sha256sum < $PSF | cut -c1-16)" = $PSF_SHA ] && [ "$(sha256sum < $G | cut -c1-8)" = $G_SHA ] || { echo "a pinned manifest or file differs"; exit 3; }
for d in $TREE $BT; do [ "$(find "$d" -type l | wc -l)" = 0 ] || { echo "symlink in $d"; exit 3; }; done
mkdir -p "$O" && cp -r "$TREE" "$O/tree" && cp -r "$BT" "$O/btree" || exit 3
(cd "$O/tree" && sha256sum -c --quiet "$TREE.SHA256SUMS") && (cd "$O/btree" && sha256sum -c --quiet SHA256SUMS) || { echo "tree copy check failed"; exit 3; }
cp "$PSF" "$G" "$H/job_gc104.sh" "$H/drive_gc104.sh" "$H/sum_gc104.py" "$H/drv_gate_c104.sh" "$O/" || exit 3
{ printf 'GATE_Q=%s\nGATE_L=%s\nGATE_S0=%s\n' "$Q" "$L" "$S0"; for kv in "$@"; do echo "$kv"; done; } > "$O/GATE.env"
( cd "$O" && find . -type f ! -name SHA256SUMS | sed 's|^\./||' | LC_ALL=C sort | xargs sha256sum > SHA256SUMS ) || exit 3
tar cf "$O.tar" -C "$O" . || exit 3
echo "kit $O: $(wc -l < "$O/SHA256SUMS") files, SHA256SUMS $(sha256sum < "$O/SHA256SUMS" | cut -c1-16), tar $(sha256sum < "$O.tar" | cut -c1-16) ($(du -sh "$O.tar" | cut -f1)); q $Q L $L S0 $S0 $*"
