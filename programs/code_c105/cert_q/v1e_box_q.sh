#!/bin/bash
# V1e launch gate (REG_q102_D6_v1 Sec. 3, 5; if ENGINE = nd_kw_c) on a certificate box, in the box base dir: 14
# processes of cert_q/v1e_gate_q.py at the registered (q, L, R, Rm, mband), one sample per type (seed 7771, s = 0), mode
# fast (nd_kw_fast, code_r1 as registered) and mode c (the fast path nd_kw_c), each in its own scope (cert_q/scope_q.sh,
# MemoryMax MEM GB).  Per mode the type lines are concatenated in type order; PASS iff the two files are byte-identical
# with 7 lines each.  Output v1e/V1E_fast.txt, v1e/V1E_c.txt, v1e/V1E_GATE.txt.  usage: cert_q/v1e_box_q.sh L R [MEM_GB=48]
set -u
L=$1; R=$2; MEM=${3:-48}
B=$(cd "$(dirname "$0")/.." && pwd)
PY=REDACTED_PATH/venv-box/bin/python
[ -x "$PY" ] || PY=REDACTED_PATH/venv/bin/python
cd $B || exit 2
. cert_q/scope_q.sh
Q=$($PY -I -B -c 'import json, sys; print(json.load(open(sys.argv[1]))["q"])' prereg_q103/pw_s3_q103_FINAL.json) || { echo "registration prereg_q103/pw_s3_q103_FINAL.json missing"; exit 2; }
mkdir -p v1e
st=$(date -u +%s)
export PY Q L R MEM st
for m in fast c; do for t in bulk L0 L1 L2 R0 R1 R2; do echo $m $t; done; done | xargs -P ${GATE_PAR:-14} -L 1 bash -c 'run_scoped qec-REDACTED_NAME-c103g-v1e-$0-$1-$st $MEM v1e/V1E_$0_$1.txt $PY -I -B cert_q/v1e_gate_q.py $0 $Q $L $R $R $((R + 1)) 7771 $1 2>> v1e/errors.log'
for m in fast c; do for t in bulk L0 L1 L2 R0 R1 R2; do cat v1e/V1E_${m}_$t.txt; done > v1e/V1E_$m.txt; done
hf=$(sha256sum < v1e/V1E_fast.txt | cut -c1-64); hc=$(sha256sum < v1e/V1E_c.txt | cut -c1-64)
nf=$(wc -l < v1e/V1E_fast.txt); nc=$(wc -l < v1e/V1E_c.txt)
ok=FAIL; [ "$hf" = "$hc" ] && [ "$nf" = 7 ] && [ "$nc" = 7 ] && ok=PASS
echo "V1e gate q=$Q L=$L R=$R: fast $hf ($nf lines), c $hc ($nc lines): $ok" > v1e/V1E_GATE.txt
cat v1e/V1E_GATE.txt
[ $ok = PASS ]
