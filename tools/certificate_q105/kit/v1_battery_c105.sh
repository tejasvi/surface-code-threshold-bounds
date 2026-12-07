#!/bin/bash
# V1 battery at one small geometry through code_r2's engine, q = .105 (REDACTED_NAME desk, written by successor REDACTED_NAME; q = .104's
# cert104/c104/kit/v1_battery_c104.sh REDACTED_SHA with q .105 and the certificate snapshot code_c105, whose root holds the
# final pin tree_k10pin byte-identical; R = 1.5L - 1, Rm = R, mband = R + 1): for each of the 7 types, 3 samples, seed 777,
# v1_types_c.py with driver post3rc in two separate processes (a, b) and with post3r, every run under SNAP/vrun_r2.py T;
# prints per type whether a == b == post3r (stage-1 outputs of all 9 windows | committed C, and events), comparing the
# outputs without vrun_r2's trailer line (kept in the .txt files). Run by kit/vsuite_c105.sh (one core, own scope, guard).
# usage: v1_battery_c105.sh SNAP L OUTDIR
set -u
C=$1; L=$2; R=$(( 3 * L / 2 - 1 )); D=$3; mkdir -p "$D"
PY=REDACTED_PATH/venv/bin/python
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 OPENBLAS_CORETYPE=REDACTED_BLAS_KERNEL
export S3P_MARG=ndr16 S3P_NO_MWPM=1
ok=0; bad=0
body() { awk '!/^vrun_r2: /' "$1"; }
for t in bulk L0 L1 L2 R0 R1 R2; do
  for run in a b; do "$PY" -I -B "$C/vrun_r2.py" T v1_types_c.py post3rc 0.105 $L $R $R $((R + 1)) 3 777 $t > "$D/v1_${L}_${t}_rc_$run.txt" || exit 4; done
  "$PY" -I -B "$C/vrun_r2.py" T v1_types_c.py post3r 0.105 $L $R $R $((R + 1)) 3 777 $t > "$D/v1_${L}_${t}_r.txt" || exit 4
  if cmp -s <(body "$D/v1_${L}_${t}_rc_a.txt") <(body "$D/v1_${L}_${t}_rc_b.txt") && cmp -s <(body "$D/v1_${L}_${t}_rc_a.txt") <(body "$D/v1_${L}_${t}_r.txt"); then
    ok=$((ok + 1)); echo "V1 L=$L R=$R $t identical $(body "$D/v1_${L}_${t}_rc_a.txt" | sha256sum | cut -c1-8)"
  else bad=$((bad + 1)); echo "V1 L=$L R=$R $t MISMATCH"; fi
done
echo "V1 q=0.105 L=$L R=$R (vrun_r2 T): $ok/7 types identical (post3rc a == b == post3r), $bad mismatches"
