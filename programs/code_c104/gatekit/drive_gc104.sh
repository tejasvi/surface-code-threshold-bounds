#!/bin/bash
# REDACTED_NAME gate session driver of the q = .104 certificate (REG_q104 Sec. 8: C-G6@L, C-V1K3@L, C-V1F@L, C-V6@L, and C-V3,
# C-V4, C-G1, C-G2, C-G3; the pilot's and Stage 2's gatekit/drive_g104.sh, code_s2, with the certificate's names and role
# C), on a box inside its qrun unit under the core-h guard:
#   qrun.sh REDACTED_NAME gc<ROLE> '<venv python> -I KIT/coreh_guard_v2.py RUN/../guard.log CAP --run -- bash KIT/drive_gc104.sh ROLE RUN'
# ROLE is A, B, C, or BC / AC (the roles one after another on one box).  One phase per role (REDACTED_NAME's psched_ff.py: every
# job in its own scope with MemoryMax, first fit under GATE_CAP):
#   A: cd3 and cd1 x 7 types (3 lean samples each, the same seeds), V1-final on tree and btree (7 processes each),
#      V6 x 21 (7 types x 3 samples)
#   B: cd3 and cd1 x 7 types, V1-final on tree (the second box)
#   C: V3 at (GATE_V3L, 1.5 GATE_V3L - 1) (default (24, 35)): GATE_V3N (15) one-sample runs with Rm = R (seeds 3110 + k)
#      and as many with Rm = L - 1 (seeds 3130 + k); V4 there on 8 x 8 blocks, n = GATE_V4N (5), seeds 4102 and 4104
#      (q = .102's V-suite parameters, q = GATE_Q); beside the phase, in their own scopes: the driver gate
#      drv_gate_c104.sh RUN (C-G1, C-G2; MemoryMax GATE_MD, default 80 GiB, 16 at a time) and the tree's stall gate
#      cert_q/stall_gate_q.sh GATE_SL R 9412404 GATE_SC GATE_SN (C-G3; registered 24 35 9412404 600 5; 2 x GATE_SN scopes
#      of 32 GiB), run unchanged from a writable copy RUN/stalltree of the kit's read-only tree (the script writes
#      stallgate/ beside itself; the copy's script is checked byte-equal to the kit's) and its stallgate/ copied to
#      RUN/stallgate, so the phase runs under GATE_CAP minus
#      those MemoryMax (not with GATE_NOSCOPE=1, the tree's no-scope switch for host00 TEST runs); the role waits for
#      both.
# MemoryMax per job: GATE_M3 (cd3), GATE_M1 (cd1, v1), GATE_MV (v6), GATE_M34 (v3; v4 twice it), from GATE.env (defaults
# 64 / 48 / 80 / 8 GiB); job wall limit GATE_WALL (default 5400 s), phase window GATE_WINDOW (default 7200 s).  Then
# sum_gc104.py writes RUN/GATE_SUMMARY.txt (for the operator; the verdict lines are made on REDACTED_NAME from the raw outputs by
# kit/verdict_c104.py).  RUN/STOP skips the phases not yet begun.  Writes only under RUN.
set -u
C=$(cd "$(dirname "$0")" && pwd)
ROLE=$1; RUN=$2
P=${PWB_PY:-REDACTED_PATH/venv-box/bin/python}
. "$C/GATE.env"
export PSCHED_OWN=qec-REDACTED_NAME-gc PWB_PY=$P PSCHED_JOB=job_gc104.sh
mkdir -p "$RUN" || exit 2
lg() { echo "$(date -u +%FT%TZ) [drive] $*"; }
case "$ROLE" in A|B|C|BC|AC) ;; *) lg "role $ROLE? (A, B, C, BC or AC)"; exit 2 ;; esac
lg "start host $(hostname) kit $C run $RUN role $ROLE q $GATE_Q L $GATE_L S0 $GATE_S0"
{ (cd "$C" && sha256sum -c --quiet SHA256SUMS && echo "kit SHA256SUMS ok: $(sha256sum < SHA256SUMS | cut -c1-8)")
  "$P" -I -c 'import numpy, scipy; print("numpy", numpy.__version__, "scipy", scipy.__version__)'
  uname -r; command grep -m1 "model name" /proc/cpuinfo; nproc --all; command grep MemTotal /proc/meminfo; } > "$RUN/platform.txt" 2>&1
M1=${GATE_M1:-48}; M3=${GATE_M3:-64}; MV=${GATE_MV:-80}; M34=${GATE_M34:-8}; MD=${GATE_MD:-80}; WL=${GATE_WALL:-5400}
V3L=${GATE_V3L:-24}; V3R=$(( 3 * V3L / 2 - 1 )); V3N=${GATE_V3N:-15}
SL=${GATE_SL:-24}; SR=$(( 3 * SL / 2 - 1 )); SC=${GATE_SC:-600}; SN=${GATE_SN:-5}; DP=${GATE_PAR:-16}
for X in $(echo "$ROLE" | fold -w1); do
  J=$RUN/jobs_g$X.txt
  { case $X in
      A|B) i=0; for t in bulk L0 L1 L2 R0 R1 R2; do
             echo "$M3 $WL cd3-$t cd3 $t $i"; echo "$M1 $WL cd1-$t cd1 $t $i"; i=$((i + 1)); done
           for j in 0 1 2 3 4 5 6; do echo "$M1 $WL v1-tree-$j v1 tree $j"; done ;;
    esac
    case $X in
      A) for j in 0 1 2 3 4 5 6; do echo "$M1 $WL v1-btree-$j v1 btree $j"; done
         i=0; for t in bulk L0 L1 L2 R0 R1 R2; do for k in 0 1 2; do echo "$MV $WL v6-$t-$k v6 $t $i $k"; done; i=$((i + 1)); done ;;
      C) for k in $(seq 0 $((V3N - 1))); do echo "$M34 $WL v3a-$k v3 $V3R $((3110 + k))"; done
         for k in $(seq 0 $((V3N - 1))); do echo "$M34 $WL v3b-$k v3 $((V3L - 1)) $((3130 + k))"; done
         echo "$((2 * M34)) $WL v4-c0 v4 4102"; echo "$((2 * M34)) $WL v4-c1 v4 4104" ;;
    esac; } > "$J"
  [ -s "$J" ] || { lg "role $X: no jobs"; exit 2; }
  if [ -e "$RUN/STOP" ]; then lg "STOP file: skip phase g$X"; continue; fi
  CAPX=${GATE_CAP:-2650}
  if [ $X = C ]; then
    [ "${GATE_NOSCOPE:-0}" = 1 ] || CAPX=$(( CAPX - DP * MD - 2 * SN * 32 ))   # GATE_NOSCOPE=1: a host00 TEST, no scopes
    lg "role C: driver gate (MemoryMax $MD GiB, $DP at a time) and stall gate ($SL $SR 9412404 $SC $SN) beside the phase; phase GATE_CAP $CAPX"
    bash "$C/drv_gate_c104.sh" "$RUN" "$MD" > "$RUN/drv_gate.out" 2>&1 &
    bgd=$!
    STT=$RUN/stalltree
    if cp -r "$C/tree" "$STT" && chmod -R u+w "$STT" && cmp -s "$C/tree/cert_q/stall_gate_q.sh" "$STT/cert_q/stall_gate_q.sh"; then
      (cd "$STT" && bash cert_q/stall_gate_q.sh $SL $SR 9412404 $SC $SN) > "$RUN/stall_gate.out" 2>&1 &
      bgs=$!
    else
      lg "role C: the stall gate's tree copy failed"; (exit 3) & bgs=$!
    fi
  fi
  lg "phase g$X: $(wc -l < "$J") jobs"
  "$P" -I "$C/psched_ff.py" "$J" "$RUN/g$X" "qec-REDACTED_NAME-gc-g$X" "${GATE_WINDOW:-7200}" "${GATE_NW:-180}" "$CAPX" "${GATE_FLOOR:-20}" ${GATE_RESERVE:-}
  lg "phase g$X rc=$?"
  if [ $X = C ]; then
    wait $bgd
    lg "driver gate rc=$?: $(tail -n 1 "$RUN/drvgate/DRV_GATE.txt" 2>/dev/null | cut -c1-200)"
    wait $bgs
    rs=$?
    [ -d "$RUN/stalltree/stallgate" ] && cp -r "$RUN/stalltree/stallgate" "$RUN/stallgate"
    lg "stall gate rc=$rs: $(tail -n 1 "$RUN/stallgate/STALL_GATE.txt" 2>/dev/null | cut -c1-200)"
  fi
done
"$P" -I -B "$C/sum_gc104.py" "$RUN" "$ROLE" > "$RUN/GATE_SUMMARY.txt" 2>&1
lg "summary rc=$?: $(tail -n 1 "$RUN/GATE_SUMMARY.txt")"
lg "done"
