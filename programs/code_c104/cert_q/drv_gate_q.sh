#!/bin/bash
# Driver gate of the q = .102 certificate at the registered (q, L, R) with the selected engine ENG (REG_q102_D6_v1
# Sec. 3, 5, 6; REDACTED_NAME's two code_r2 launch gates and REDACTED_NAME's MemoryMax / NW rule, 30 Oct).  In the box base dir, every
# process in its own scope (cert_q/scope_q.sh, MemoryMax MEM GB), with its own seeds below 1e10 (never certificate seeds):
#   cd_<type>  cert_driver.py ENG with FULL = 1, 3 samples per type, seed 9_480_000_000 + 1000 * type_index (the production
#              path including the full-record work): the production peak is the largest maxrss_mb of these records;
#   p2_<type>  (ENG code_r2 only) REDACTED_NAME's post3r2.py on the same seeds: driver equivalence (c0sha, flag/long/nres/reach
#              and rmax_w identical for every sample);
#   rsA, rsB   resume equivalence (bulk, seed 9_480_100_000, FULL = 0): 3 samples in one process vs 1 sample, then a fresh
#              process resuming to 3 (cert_driver resumes by line count): records 1 and 2 identical but for t_pw/maxrss_mb.
# cert_q/drv_check_q.py writes drvgate/DRV_GATE.txt: PASS iff every check passes; it states the peak, MemoryMax =
# ceil(1.25 x peak) GiB and NW = min(192, floor(2650 / MemoryMax)).  usage: cert_q/drv_gate_q.sh L R ENG [MEM_GB=48]
set -u
L=$1; R=$2; ENG=$3; MEM=${4:-48}
case $ENG in nd_kw_c|code_r2) ;; *) echo "unknown engine $ENG"; exit 2 ;; esac
B=$(cd "$(dirname "$0")/.." && pwd)
PY=REDACTED_PATH/venv-box/bin/python
[ -x "$PY" ] || PY=REDACTED_PATH/venv/bin/python
cd $B || exit 2
. cert_q/scope_q.sh
Q=$($PY -I -B -c 'import json, sys; print(json.load(open(sys.argv[1]))["q"])' prereg_q103/pw_s3_q103_FINAL.json) || { echo "registration prereg_q103/pw_s3_q103_FINAL.json missing"; exit 2; }
mkdir -p drvgate
[ -n "$(ls drvgate 2>/dev/null)" ] && { echo "drvgate/ is not empty: refusing"; exit 5; }
st=$(date -u +%s)
export PY Q L R MEM st ENG
{ for ti in 0 1 2 3 4 5 6; do echo cd $ti; [ $ENG = code_r2 ] && echo p2 $ti; done; echo rsA 0; echo rsB 0; } | xargs -P ${GATE_PAR:-16} -L 1 bash -c '
  t=(bulk L0 L1 L2 R0 R1 R2); s=$((9480000000 + 1000 * $1)); u=qec-REDACTED_NAME-c103g-drv-$0-$1-$st
  case $0 in
    cd)  run_scoped $u $MEM drvgate/cd_${t[$1]}.log $PY -I -B cert_driver.py $Q $L $R $R $((R + 1)) 3 $s drvgate/cd_${t[$1]}.jsonl - ${t[$1]} 1 $ENG ;;
    p2)  run_scoped $u $MEM drvgate/p2_${t[$1]}.log $PY -I -B post3r2.py $Q $L $R $R $((R + 1)) 3 $s drvgate/p2_${t[$1]}.jsonl - ${t[$1]} ;;
    rsA) run_scoped $u $MEM drvgate/rsA.log $PY -I -B cert_driver.py $Q $L $R $R $((R + 1)) 3 9480100000 drvgate/rsA.jsonl - bulk 0 $ENG ;;
    rsB) run_scoped $u $MEM drvgate/rsB.log $PY -I -B cert_driver.py $Q $L $R $R $((R + 1)) 1 9480100000 drvgate/rsB.jsonl - bulk 0 $ENG ;;
  esac 2>> drvgate/errors.log'
run_scoped qec-REDACTED_NAME-c103g-drv-rsB2-$st $MEM drvgate/rsB2.log $PY -I -B cert_driver.py $Q $L $R $R $((R + 1)) 3 9480100000 drvgate/rsB.jsonl - bulk 0 $ENG 2>> drvgate/errors.log
$PY -I -B cert_q/drv_check_q.py drvgate $Q $L $R $ENG
