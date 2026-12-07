#!/bin/bash
# V6 launch gate at the registered (q, L, R) (REG_q102_D6_v1 Sec. 5: 3 samples per type, ADDENDUM_V6) with the selected
# engine: v6_gauge_r.py through the engine's validation runner with trim off (V6 compares weights: vrun_c.py F for
# nd_kw_c, vrun_r2.py F for code_r2), split into 21 processes (type t, sample k = 0, 1, 2: one sample from seed
# 6773 + 100 * type_index + k), each in its own scope (cert_q/scope_q.sh, MemoryMax MEM GB), in the box base dir.  Pass
# iff all 21 report output, weight and flag/nres mismatches 0.  Output v6gate/V6_<type>_<k>.txt and v6gate/V6_GATE.txt.
# usage: cert_q/v6_gate_q.sh L R [MEM_GB=48] [ENG=nd_kw_c]
set -u
L=$1; R=$2; MEM=${3:-48}; ENG=${4:-nd_kw_c}
case $ENG in nd_kw_c) RUN=vrun_c.py ;; code_r2) RUN=vrun_r2.py ;; *) echo "unknown engine $ENG"; exit 2 ;; esac
B=$(cd "$(dirname "$0")/.." && pwd)
PY=REDACTED_PATH/venv-box/bin/python
[ -x "$PY" ] || PY=REDACTED_PATH/venv/bin/python
cd $B || exit 2
. cert_q/scope_q.sh
Q=$($PY -I -B -c 'import json, sys; print(json.load(open(sys.argv[1]))["q"])' prereg_q103/pw_s3_q103_FINAL.json) || { echo "registration prereg_q103/pw_s3_q103_FINAL.json missing"; exit 2; }
mkdir -p v6gate
st=$(date -u +%s)
export PY Q L R MEM st RUN
for ti in 0 1 2 3 4 5 6; do for k in 0 1 2; do echo $ti $k; done; done | xargs -P ${GATE_PAR:-21} -L 1 bash -c 't=(bulk L0 L1 L2 R0 R1 R2); run_scoped qec-REDACTED_NAME-c103g-v6-$0-$1-$st $MEM v6gate/V6_${t[$0]}_$1.txt $PY -I -B $RUN F v6_gauge_r.py $Q $L $R $R $((R + 1)) 1 $((6773 + 100 * $0 + $1)) ${t[$0]} 2>> v6gate/errors.log'
n=0
for t in bulk L0 L1 L2 R0 R1 R2; do for k in 0 1 2; do
  command grep '^V6 q=' v6gate/V6_${t}_$k.txt 2>/dev/null | tail -1 | command grep -q 'output mismatches 0, weight mismatches 0, flag/nres mismatches 0' && n=$((n + 1))
done; done
echo "V6 gate q=$Q L=$L R=$R engine $ENG: $n/21 (7 types x 3 samples) pass $( [ $n = 21 ] && echo PASS || echo FAIL)" > v6gate/V6_GATE.txt
cat v6gate/V6_GATE.txt
[ $n = 21 ]
