#!/bin/bash
# Guarded runner for one certificate kit-test step on the host00 (light rule: one core, threads 1, the job in its own
# system scope with MemoryMax 16G, MemorySwapMax 0 and CPUQuota 100%, under coreh_guard_v2 --run with cap 0.15 core-h;
# plain timeout 585 inside, never --foreground; the margin study's kit/trun_m103.sh with the certificate's names): runs
# the test script beside this file (kit/test_c104_local.sh).
#   kit/trun_c104.sh STEP RUN [ARG...]   -> REDACTED_NAME/cert104/c104/test/logs/<basename RUN>_<STEP>.out (refuses to overwrite)
set -u
STEP=$1; RUN=$2; shift 2
KD=$(cd "$(dirname "$0")" && pwd)
MB=REDACTED_PATH/cert104/c104
G=REDACTED_PATH/cc50/rung3/shared_tools/coreh_guard_v2_20261023T0655Z/coreh_guard_v2.py
PY=REDACTED_PATH/venv/bin/python
OUT=$MB/test/logs/$(basename $RUN)_$STEP.out
mkdir -p $MB/test/logs $MB/htmp
[ -e "$OUT" ] && { echo "refusing to overwrite $OUT"; exit 3; }
U=qec-REDACTED_NAME-c104test-$(date -u +%s)-$$
"$PY" -I -B "$G" "$OUT.guard" 0.15 --run -- sudo -n systemd-run --scope --quiet --uid=$(id -u) --gid=$(id -g) --unit=$U \
  -p MemoryMax=16G -p MemorySwapMax=0 -p CPUQuota=100% -- env HOME=$HOME PATH=$PATH TMPDIR=$MB/htmp timeout -k 10 585 \
  bash $KD/test_c104_local.sh "$STEP" "$RUN" "$@" > "$OUT" 2>&1
echo "rc=$? $(date -u +%H:%M:%SZ) $STEP (scope $U)"; tail -40 "$OUT"
