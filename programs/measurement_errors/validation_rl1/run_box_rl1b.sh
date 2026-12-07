#!/bin/bash
# developer 2 D1: one group of the V2/V4/V6 re-run on a box: NPROC parallel copies of test_validations_rl1b.py with VTESTS=TESTS
# (seeds S0..S0+NPROC-1, NS samples each) at (L, R, p); outputs out_TAG_s*.txt, rc_TAG_s*.txt, done_TAG.txt here.
# usage: bash run_box_rl1b.sh TESTS L R P NS NPROC S0 TAG
set -u
D=work/measurement_errors/val_rl1
TESTS=$1; L=$2; R=$3; PP=$4; NS=$5; NPROC=$6; S0=$7; TAG=$8
PY=work/venv-node/bin/python
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
cd "$D" || exit 2
echo "start $(date -u +%FT%TZ) tests=$TESTS L=$L R=$R p=$PP ns=$NS seeds=$S0..$((S0 + NPROC - 1))" > "start_$TAG.txt"
for k in $(seq 0 $((NPROC - 1))); do
  s=$((S0 + k))
  ( VTESTS="$TESTS" "$PY" -I -B test_validations_rl1b.py "$L" "$R" "$PP" "$NS" "$s" > "out_${TAG}_s$s.txt" 2>&1; echo "rc=$? seed=$s end=$(date -u +%FT%TZ)" > "rc_${TAG}_s$s.txt" ) &
done
wait
echo "ALL DONE $(date -u +%FT%TZ)" > "done_$TAG.txt"
