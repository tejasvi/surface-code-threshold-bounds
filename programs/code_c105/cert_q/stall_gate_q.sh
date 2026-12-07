#!/bin/bash
# Stall gate of the q = .102 certificate (REDACTED_NAME, 30 Oct; a code_r2 launch gate): V4 seed SEED at (L, R) on a planar code
# of 8 x 8 blocks (REDACTED_NAME's V4a job fullcode_pw_r.py 0.102 24 35 35 36 8 8 5 9412404 ran 51+ min without output under
# code_r2; its twin seed took ~45 s), one sample per job (cert_q/v4_one_q.py, samples k = 0 .. N-1 of that seed) under
# code_r2 and under nd_kw_c on the same box, each job in its own scope (cert_q/scope_q.sh, MemoryMax MEM GB) with a cap of
# CAP s (timeout -s USR1 -k 15: faulthandler dumps every stack to the job's output, then SIGKILL; no core dump).  cert_q/stall_check_q.py writes stallgate/STALL_GATE.txt with the
# decision: a code_r2 stall inside a stage-1 window solve that nd_kw_c does not share -> code_r2 allowed: no.
# usage: cert_q/stall_gate_q.sh L R SEED CAP N [MEM_GB=32]     (registered: 24 35 9412404 600 5)
set -u
L=$1; R=$2; SEED=$3; CAP=$4; N=$5; MEM=${6:-32}
B=$(cd "$(dirname "$0")/.." && pwd)
PY=REDACTED_PATH/venv-box/bin/python
[ -x "$PY" ] || PY=REDACTED_PATH/venv/bin/python
cd $B || exit 2
. cert_q/scope_q.sh
mkdir -p stallgate
[ -n "$(ls stallgate 2>/dev/null)" ] && { echo "stallgate/ is not empty: refusing"; exit 5; }
st=$(date -u +%s)
export PY L R SEED CAP MEM st
for e in r2 c; do for k in $(seq 0 $((N - 1))); do echo $e $k; done; done | xargs -P ${GATE_PAR:-$((2 * N))} -L 1 bash -c '
  run_scoped qec-REDACTED_NAME-c103g-stall-$0-$1-$st $MEM stallgate/st_$0_$1.txt timeout --foreground -s USR1 -k 15 $CAP $PY -I -B cert_q/v4_one_q.py $0 0.102 $L $R $R $((R + 1)) 8 8 $SEED $1 2>> stallgate/errors.log'
$PY -I -B cert_q/stall_check_q.py stallgate $L $R $SEED $CAP $N
