#!/bin/bash
# drv_gate_f.sh (REDACTED_NAME desk, written by successor REDACTED_NAME): the frames driver gate of the q = .105 certificate (REG_q105
# Sec. 8 row 15: C-G1 driver equivalence and C-G2 resume, kind frames; RUNNER_FORMS_c105_v1.md R4), the pin's
# cert_q/drv_gate_q.sh for S1's joint driver: for each of the seven job kinds (bulk-only, L/R full, riderless and union)
# s1drv/s1drv.py at K 3 and at K 1, 3 samples on seed 9,480,000,000 + 1000 x job-kind index (REDACTED_NAME's driver-gate ledger
# range), and the resume pair rsA / rsB (L-full, seed 9,480,100,000: 3 samples in one process against 1 sample, then a
# fresh process resuming to 3 by line count); then kit/drvgate_c105/drv_check_f.py writes DRV_GATE.txt. Records go to
# OUT/k3_<kind>.jsonl, k1_<kind>.jsonl, rsA.jsonl, rsB.jsonl (each run's stderr to OUT/<name>.log).
# Box mode (in the box base dir, on REDACTED_NAME's word for a box session): every process in its own scope
# (cert_q/scope_q.sh, MemoryMax MEM GB), TREE ".", s1drv/s1drv.py of the snapshot, q from prereg_c105's FINAL, OUT drvgate/.
# Main-VM dry mode (no box): DRV_LOCAL_TREE = a tree dir; one process after another, s1drv.py from the kit's s1drv/, q 0.105.
# DRV_DRY=1 prints the job commands only.
# usage: kit/drvgate_c105/drv_gate_f.sh L R [MEM_GB=128]          (box)
#        DRV_LOCAL_TREE=TREE kit/drvgate_c105/drv_gate_f.sh L R OUTDIR   (host00)
set -u
L=${1:?L}; R=${2:?R}
[ $((2 * R)) = $((3 * L - 2)) ] || { echo "R must be 1.5L - 1"; exit 2; }
KD=$(cd "$(dirname "$0")" && pwd -P)
PY=REDACTED_PATH/venv-box/bin/python
[ -x "$PY" ] || PY=REDACTED_PATH/venv/bin/python
if [ -n "${DRV_LOCAL_TREE:-}" ]; then
  TREE=$(cd "$DRV_LOCAL_TREE" && pwd -P) || exit 2; OUT=${3:?OUTDIR}; S1=$(cd "$KD/../../s1drv" && pwd -P)/s1drv.py; Q=0.105
else
  MEM=${3:-128}; B=$(pwd -P); TREE=.; OUT=drvgate; S1=s1drv/s1drv.py
  Q=$($PY -I -B -c 'import json, sys; print(json.load(open(sys.argv[1]))["q"])' prereg_c105/pw_s3_c105_FINAL.json) || { echo "prereg_c105/pw_s3_c105_FINAL.json missing (run in the box base dir)"; exit 2; }
  [ -n "${DRV_DRY:-}" ] || . cert_q/scope_q.sh
fi
JOBS="bulk-only:bulk:bulk L-full:L:L0,L1,L2,bulk L-riderless:L:L0,L1,L2 L-union:L:L2,bulk R-full:R:R0,R1,R2,bulk R-riderless:R:R0,R1,R2 R-union:R:R2,bulk"
cmds() {
  i=0
  for j in $JOBS; do
    nm=${j%%:*}; x=${j#*:}; fr=${x%%:*}; tg=${x#*:}; s=$((9480000000 + 1000 * i)); i=$((i + 1))
    for k in 3 1; do echo "k${k}_$nm $PY -I -B $S1 $TREE $k $Q $L $R $R $((R + 1)) $fr $tg 3 $s $OUT/k${k}_$nm.jsonl - code_r2"; done
  done
  echo "rsA $PY -I -B $S1 $TREE 3 $Q $L $R $R $((R + 1)) L L0,L1,L2,bulk 3 9480100000 $OUT/rsA.jsonl - code_r2"
  echo "rsB $PY -I -B $S1 $TREE 3 $Q $L $R $R $((R + 1)) L L0,L1,L2,bulk 1 9480100000 $OUT/rsB.jsonl - code_r2"
}
if [ -n "${DRV_DRY:-}" ]; then cmds; echo "rsB2 (rsB resumed to 3 samples) then drv_check_f.py $OUT $Q $L $R code_r2"; exit 0; fi
mkdir -p "$OUT" || exit 3
[ -n "$(ls "$OUT" 2>/dev/null)" ] && { echo "$OUT is not empty: refusing"; exit 5; }
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 OPENBLAS_CORETYPE=REDACTED_BLAS_KERNEL
export S3P_MARG=ndr16 S3P_NO_MWPM=1 PYTHONDONTWRITEBYTECODE=1
st=$(date -u +%s)
cmds | { while read -r name cmd; do                   # host00: one after another; box: all 16 at once, then wait
  if [ -n "${DRV_LOCAL_TREE:-}" ]; then $cmd > /dev/null 2> "$OUT/$name.log"
  else run_scoped qec-REDACTED_NAME-c105g-drvf-$name-$st $MEM "$OUT/$name.log" $cmd & fi
done; wait; }
r2="$PY -I -B $S1 $TREE 3 $Q $L $R $R $((R + 1)) L L0,L1,L2,bulk 3 9480100000 $OUT/rsB.jsonl - code_r2"
if [ -n "${DRV_LOCAL_TREE:-}" ]; then $r2 > /dev/null 2> "$OUT/rsB2.log"; else run_scoped qec-REDACTED_NAME-c105g-drvf-rsB2-$st $MEM "$OUT/rsB2.log" $r2; fi
$PY -I -B "$KD/drv_check_f.py" "$OUT" "$Q" "$L" "$R" code_r2
