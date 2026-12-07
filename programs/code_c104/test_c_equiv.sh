#!/bin/bash
# Equivalence of the hedge fast path with the registered code (certificate mode S3P_NO_MWPM=1, S3P_MARG=ndr16, 1 core):
#   test_c_equiv.sh SNAPDIR OUTDIR PART
# PART r: post3r vs post3rc, all 7 types at (L, R) = (8, 11), (8, 15), (12, 23), q = .10/.102
# PART a: post3 vs post3c, all 5 types at (L, R) = (16, 15), (24, 23), (32, 31), q = .10
# PART b: post3 vs post3c, bulk/L1/R0 at (64, 63), q = .10; certificate records (post3.py vs post3c.py CLI) at (24, 23)
# Per config: v1_types_c.py output (per-sample sha of all window outputs + committed C, events) must be byte-identical.
set -u
C=$1; O=$2; PART=$3
PY=REDACTED_PATH/venv/bin/python
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 OPENBLAS_CORETYPE=REDACTED_BLAS_KERNEL
export S3P_MARG=ndr16 S3P_NO_MWPM=1
mkdir -p $O
nd=0; nok=0
cmpdrv() {   # cmpdrv D1 D2 q L R ns seed bt
  a=$O/$1_$3_$4_$5_$8.txt; b=$O/$2_$3_$4_$5_$8.txt
  (cd $C && $PY -I v1_types_c.py $1 $3 $4 $5 $5 $(($5 + 1)) $6 $7 $8) > $a || { echo "FAIL run $1 $*"; return; }
  (cd $C && $PY -I v1_types_c.py $2 $3 $4 $5 $5 $(($5 + 1)) $6 $7 $8) > $b || { echo "FAIL run $2 $*"; return; }
  nd=$((nd + 1))
  if cmp -s $a $b && [ "$(wc -l < $a)" = "$6" ]; then nok=$((nok + 1)); else echo "DIFF $1/$2 q=$3 L=$4 R=$5 $8"; fi
}
case $PART in
  r) for lr in "8 11" "8 15" "12 23"; do set -- $lr
       for bt in bulk L0 L1 L2 R0 R1 R2; do cmpdrv post3r post3rc 0.102 $1 $2 2 $((700 + $1 + $2)) $bt; done
     done
     cmpdrv post3r post3rc 0.10 8 15 3 777 bulk ;;
  a) for lr in "16 15" "24 23" "32 31"; do set -- $lr
       for bt in bulk L0 L1 R0 R1; do cmpdrv post3 post3c 0.10 $1 $2 3 $((500 + $1)) $bt; done
     done ;;
  b) for bt in bulk L1 R0; do cmpdrv post3 post3c 0.10 64 63 1 64064 $bt; done
     for drv in post3 post3c; do
       (cd $C && $PY -I $drv.py 0.10 24 23 23 24 4 2424 $O/rec_$drv.jsonl - L1 > /dev/null) || echo "FAIL run $drv.py"
     done
     jq -c 'del(.t_pw, .t_mwpm, .tmatch)' $O/rec_post3.jsonl > $O/rec_post3.cmp; jq -c 'del(.t_pw, .t_mwpm, .tmatch)' $O/rec_post3c.jsonl > $O/rec_post3c.cmp
     nd=$((nd + 1)); cmp -s $O/rec_post3.cmp $O/rec_post3c.cmp && [ "$(wc -l < $O/rec_post3.cmp)" = 4 ] && nok=$((nok + 1)) || echo "DIFF certificate records" ;;
esac
echo "test_c_equiv part $PART: $nok of $nd configs byte-identical"
