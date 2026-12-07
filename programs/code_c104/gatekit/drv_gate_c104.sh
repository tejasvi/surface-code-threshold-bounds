#!/bin/bash
# REDACTED_NAME: the driver gate of the q = .104 certificate (C-G1 driver equivalence and C-G2 resume, REG_q104 Sec. 8, as REG_q102
# Addendum 3), the q = .104 wrapper of the mpk2 tree's cert_q/drv_gate_q.sh (sha256 in the gate kit's SHA256SUMS; the
# tree untouched) with two changes only: q comes from the kit's GATE.env (GATE_Q; the tree's script reads it from
# prereg_q103/pw_s3_q103_FINAL.json, which a gate kit does not hold), and the outputs go to RUNDIR/drvgate (the tree's
# script writes drvgate/ inside the tree).  Every command, seed and check is the tree script's: in the kit's tree dir,
# every process in its own scope (the tree's cert_q/scope_q.sh, MemoryMax MEM GiB), seeds below 1e10 (never certificate
# seeds):
#   cd_<type>  cert_driver.py code_r2 with FULL = 1, 3 samples per type, seed 9,480,000,000 + 1000 x type index;
#   p2_<type>  REDACTED_NAME's post3r2.py on the same seeds (driver equivalence: c0sha, flag/long/nres/reach, rmax_w);
#   rsA, rsB   resume: bulk, seed 9,480,100,000, FULL = 0: 3 samples in one process vs 1 sample, then a fresh process
#              resuming to 3 (rsB2).
# Then the tree's cert_q/drv_check_q.py RUNDIR/drvgate Q L R code_r2 writes RUNDIR/drvgate/DRV_GATE.txt (PASS iff every
# check passes).  At (L, R) = (GATE_L, 1.5 GATE_L - 1).  Called by drive_gc104.sh role C (or by hand).
# usage: drv_gate_c104.sh RUNDIR [MEM_GB=GATE_MD or 80]
set -u
K=$(cd "$(dirname "$0")" && pwd)
. "$K/GATE.env"
RUN=$(mkdir -p "${1:?RUNDIR}" && cd "$1" && pwd) || exit 2
MEM=${2:-${GATE_MD:-80}}; ENG=code_r2
Q=$GATE_Q; L=$GATE_L; R=$(( 3 * L / 2 - 1 ))
B=$K/tree
PY=${PWB_PY:-REDACTED_PATH/venv-box/bin/python}
[ -x "$PY" ] || PY=REDACTED_PATH/venv/bin/python
cd $B || exit 2
. cert_q/scope_q.sh
O=$RUN/drvgate
mkdir -p $O
[ -n "$(ls $O 2>/dev/null)" ] && { echo "$O is not empty: refusing"; exit 5; }
st=$(date -u +%s)
export PY Q L R MEM st ENG O
{ for ti in 0 1 2 3 4 5 6; do echo cd $ti; [ $ENG = code_r2 ] && echo p2 $ti; done; echo rsA 0; echo rsB 0; } | xargs -P ${GATE_PAR:-16} -L 1 bash -c '
  t=(bulk L0 L1 L2 R0 R1 R2); s=$((9480000000 + 1000 * $1)); u=qec-REDACTED_NAME-c104g-drv-$0-$1-$st
  case $0 in
    cd)  run_scoped $u $MEM $O/cd_${t[$1]}.log $PY -I -B cert_driver.py $Q $L $R $R $((R + 1)) 3 $s $O/cd_${t[$1]}.jsonl - ${t[$1]} 1 $ENG ;;
    p2)  run_scoped $u $MEM $O/p2_${t[$1]}.log $PY -I -B post3r2.py $Q $L $R $R $((R + 1)) 3 $s $O/p2_${t[$1]}.jsonl - ${t[$1]} ;;
    rsA) run_scoped $u $MEM $O/rsA.log $PY -I -B cert_driver.py $Q $L $R $R $((R + 1)) 3 9480100000 $O/rsA.jsonl - bulk 0 $ENG ;;
    rsB) run_scoped $u $MEM $O/rsB.log $PY -I -B cert_driver.py $Q $L $R $R $((R + 1)) 1 9480100000 $O/rsB.jsonl - bulk 0 $ENG ;;
  esac 2>> $O/errors.log'
run_scoped qec-REDACTED_NAME-c104g-drv-rsB2-$st $MEM $O/rsB2.log $PY -I -B cert_driver.py $Q $L $R $R $((R + 1)) 3 9480100000 $O/rsB.jsonl - bulk 0 $ENG 2>> $O/errors.log
$PY -I -B cert_q/drv_check_q.py $O $Q $L $R $ENG
