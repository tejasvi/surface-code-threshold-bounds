#!/bin/bash
# REDACTED_NAME gate job of the q = .104 certificate's gate session (REG_q104 Sec. 8: C-G6@L, C-V1K3@L, C-V1F@L, C-V6@L; the
# pilot's and Stage 2's gatekit/job_g104.sh, code_s2, with the certificate's names): one job in its own systemd scope (REDACTED_NAME's
# psched_ff.py):   job_gc104.sh RUNDIR NAME WALL_S KIND ARG...
# KIT/tree = code_q103mpk2 (the pilot's tree), KIT/btree = the q = .102 snapshot cert102/code_q102 (code_r2; the base tree
# of C-V1F@L).  KIT/GATE.env: GATE_Q, GATE_L (R = Rm = 3L/2 - 1, mband = R + 1), GATE_S0 (driver seeds GATE_S0 + 1000 x
# type index).
#   cd3 TYPE TI   tree/thr_driver.py, K = 3 window threads, 3 lean samples (FULL 0)        (C-G6@L, C-V1K3@L)
#   cd1 TYPE TI   tree/cert_driver.py, single thread, the same seeds and samples           (C-V1K3@L)
#   v1 WHICH J    WHICH/cert_q/v1_final_q.py at (q, L, R, Rm, mband), 3 per type, seed 777, process J of 7 (C-V1F@L)
#   v6 TYPE TI K  tree: vrun_r2.py F v6_gauge_r.py, one sample from seed 6773 + 100 TI + K, as the tree's
#                 cert_q/v6_gate_q.sh does with ENG code_r2 (q from GATE.env instead of the q = .103 FINAL) (C-V6@L)
#   v3 RM SEED    tree: vrun_r2.py T ccwin_pw_r.py at (GATE_V3L, 1.5 GATE_V3L - 1, RM, mband R + 1), one sample from SEED
#                 (C-V3; q = .102's V-suite V3, as q = .103's box job list ran it, at q = GATE_Q)
#   v4 SEED       tree: vrun_r2.py T fullcode_pw_r.py there with Rm = R, 8 x 8 blocks, GATE_V4N samples from SEED (C-V4)
# Outputs in RUNDIR/out: NAME.jsonl (cd*), NAME.v1 (v1), NAME.out / NAME.err, NAME.time (/usr/bin/time "%e %U %S %M").
set -u
D=$1; name=$2; wall=$3; kind=$4; shift 4
C=$(cd "$(dirname "$0")" && pwd)
. "$C/GATE.env"
Q=$GATE_Q; L=$GATE_L; R=$(( 3 * L / 2 - 1 )); S0=$GATE_S0
V3L=${GATE_V3L:-24}; V3R=$(( 3 * V3L / 2 - 1 )); V4N=${GATE_V4N:-5}
P=${PWB_PY:-REDACTED_PATH/venv-box/bin/python}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 OPENBLAS_CORETYPE=REDACTED_BLAS_KERNEL
export S3P_NO_MWPM=1 S3P_MARG=ndr16 PYTHONDONTWRITEBYTECODE=1 HOME=REDACTED_PATH
mkdir -p "$D/out"
O=$D/out/$name
run() { /usr/bin/time -a -f "%e %U %S %M" -o "$O.time" timeout -s TERM -k 20 "$wall" "$P" -I -B "$@" >> "$O.out" 2>> "$O.err" < /dev/null; }
runv() { /usr/bin/time -a -f "%e %U %S %M" -o "$O.time" timeout -s TERM -k 20 "$wall" "$P" -I -B "$@" > "$O.v1" 2>> "$O.err" < /dev/null; }
case $kind in
  cd3) run "$C/tree/thr_driver.py" "$C/tree" 3 $Q $L $R $R $((R + 1)) 3 $((S0 + 1000 * $2)) "$O.jsonl" - "$1" 0 code_r2 ;;
  cd1) run "$C/tree/cert_driver.py" $Q $L $R $R $((R + 1)) 3 $((S0 + 1000 * $2)) "$O.jsonl" - "$1" 0 code_r2 ;;
  v1)  runv "$C/$1/cert_q/v1_final_q.py" $Q $L $R $R $((R + 1)) 3 777 "$2" 7 code_r2 ;;
  v6)  cd "$C/tree" && run vrun_r2.py F v6_gauge_r.py $Q $L $R $R $((R + 1)) 1 $((6773 + 100 * $2 + $3)) "$1" ;;
  v3)  cd "$C/tree" && run vrun_r2.py T ccwin_pw_r.py $Q $V3L $V3R "$1" $((V3R + 1)) 1 "$2" ;;
  v4)  cd "$C/tree" && run vrun_r2.py T fullcode_pw_r.py $Q $V3L $V3R $V3R $((V3R + 1)) 8 8 $V4N "$1" ;;
  *) echo "job $name: kind $kind?" >> "$O.err"; exit 2 ;;
esac
