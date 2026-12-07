#!/bin/bash
# V1-final of the q = .102 certificate on a certificate box (REG_q102_D6_v1 Sec. 5, 8), in the box base dir that holds
# the registered code (cert_q/sync_to_box_q.sh): P processes of cert_q/v1_final_q.py at the registered (q, L, R, Rm,
# mband), 3 samples per type, seed 777, engine ENG, each process in its own scope (cert_q/scope_q.sh, MemoryMax MEM GB);
# concatenated and sorted -> v1final/v1f_L<L>_R<R>.txt, its sha256 and this box's prereg_q103/V1FINAL_OK line
# (.v1line).  Exit 0 iff all 21 lines are present.  usage: cert_q/v1final_box_q.sh L R P [MEM_GB=32] [ENG=nd_kw_c]
set -u
L=$1; R=$2; NP=$3; MEM=${4:-32}; ENG=${5:-nd_kw_c}
B=$(cd "$(dirname "$0")/.." && pwd)
PY=REDACTED_PATH/venv-box/bin/python
[ -x "$PY" ] || PY=REDACTED_PATH/venv/bin/python
cd $B || exit 2
. cert_q/scope_q.sh
Q=$($PY -I -B -c 'import json, sys; print(json.load(open(sys.argv[1]))["q"])' prereg_q103/pw_s3_q103_FINAL.json) || { echo "registration prereg_q103/pw_s3_q103_FINAL.json missing"; exit 2; }
mkdir -p v1final
tag=v1f_L${L}_R${R}; st=$(date -u +%s)
echo "$(date -u +%FT%TZ) start $tag NP=$NP MEM=$MEM ENG=$ENG" >> v1final/run.log
export PY Q L R NP ENG MEM tag st
seq 0 $((NP - 1)) | xargs -P ${GATE_PAR:-$NP} -I{} bash -c 'run_scoped qec-REDACTED_NAME-c103g-v1f-p{}-$st $MEM v1final/${tag}_p{}.txt $PY -I -B cert_q/v1_final_q.py $Q $L $R $R $((R + 1)) 3 777 {} $NP $ENG 2>> v1final/errors.log'
cat v1final/${tag}_p*.txt | sort -k1,1 -k2,2n > v1final/$tag.txt
sha256sum v1final/$tag.txt | cut -d' ' -f1 > v1final/$tag.sha256
echo "$(hostname -s | sed 's/^qec-//') $(cat v1final/$tag.sha256) $Q $L $R $R $((R + 1)) 3 777" > v1final/$tag.v1line
n=$(wc -l < v1final/$tag.txt)
echo "$(date -u +%FT%TZ) done $tag: $n lines" >> v1final/run.log
[ "$n" = 21 ]
