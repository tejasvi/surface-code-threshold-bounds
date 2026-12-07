#!/bin/bash
# developer 2 D1: V2/V4/V6 re-run on a box: NSEED parallel copies of test_validations_rl1.py (seeds S0..S0+NSEED-1, NS samples
# each) at (L, R, p); outputs out_L*_R*_s*.txt and rc_s*.txt in this directory, done.txt at the end. Single-threaded math.
# usage: bash run_box_rl1.sh L R P NS NSEED S0
set -u
D=work/measurement_errors/val_rl1
L=$1; R=$2; PP=$3; NS=$4; NSEED=$5; S0=$6
PY=work/venv-node/bin/python
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
cd "$D" || exit 2
echo "start $(date -u +%FT%TZ) L=$L R=$R p=$PP ns=$NS seeds=$S0..$((S0 + NSEED - 1))" > start.txt
for k in $(seq 0 $((NSEED - 1))); do
  s=$((S0 + k))
  ( "$PY" -I -B test_validations_rl1.py "$L" "$R" "$PP" "$NS" "$s" > "out_L${L}_R${R}_s$s.txt" 2>&1; echo "rc=$? seed=$s end=$(date -u +%FT%TZ)" > "rc_s$s.txt" ) &
done
wait
echo "ALL DONE $(date -u +%FT%TZ)" > done.txt
