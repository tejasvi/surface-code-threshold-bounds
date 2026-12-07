#!/bin/bash
# q = .105 kit launcher, run ON a box in its box base dir, inside its qrun unit under the core-h guard, started by the
# keeper (ops/c105_keeper.sh) as
#   QRUN_CORES=8 QRUN_MEM_GB=16 fleet/qrun.sh REDACTED_NAME c105 'cd <REGN> && python3 coreh_guard_v2.py res_c105/guard_box<B>.log CAP --base BASE --every 60 --run -- bash c105_q/c105_launch.sh B REGN'
# (REDACTED_NAME; the margin study's m103_q/m103_launch.sh with the registration name REGN, the fleet queue and the gate prefix
# of the FINAL; the chunk jobs run in their own scopes, metered by the guard as descendants).
# Refuses (nothing launched) unless, in order: the FINAL JSON == prereg_<REGN>/DESIGN_SHA256; res_c105/ empty or of this
# registration (res_c105/DESIGN_SHA); the freeze package prereg_<REGN>/ots_freeze/SHA256SUMS verified and listing this
# FINAL, its OTS stamp present and for exactly that file (c105_q/ots_check_c105.py); the FINAL's driver, threads, engine
# tag, watchdog values, NW and CAP; the box's platform records and V1 canaries made here (res_c105/); every registered box
# file at its sha256 and each memory_max_gb equal to its frozen G6 verdict (c105_q/verify_box_c105.py); the box-scope gate
# verdicts <P>-PINS, <P>-PLAT and <P>-CAN written for THIS box (c105_q/box_gates_c105.py, the box name read from the
# metadata server); and EVERY launch gate of the frozen list passing (c105_q/check_gates_v2.py FINAL prereg_<REGN> --phase
# all --box <box>). Then the registered job list rebuilt here from the FINAL (c105_q/make_c105_jobs.py into
# res_c105/jobs_all.txt; an existing copy must be identical) and the scheduler (c105_q/sched_c105.py) on the fleet queue's
# job file res_c105/jobs_box.txt, which the keeper appends to, launching only lines of res_c105/jobs_all.txt. Idempotent
# after a reboot or preemption (every gate is re-run at every launch).
# usage: c105_launch.sh B REGN      (REGN = c2 | c105 | t105, the last for kit tests only)
set -u
B=$1; REGN=$2
case "$REGN" in c2|c105|t105) ;; *) echo "bad REGN"; exit 2 ;; esac
case "$B" in ''|*[!0-9]*) echo "bad B"; exit 2 ;; esac
W=$(cd "$(dirname "$0")/.." && pwd)
cd "$W" || exit 2
PY=REDACTED_PATH/venv-box/bin/python
[ -x "$PY" ] || PY=REDACTED_PATH/venv/bin/python     # host00 (TEST); gated by <P>-PLAT
PY="$PY -I -B"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 OPENBLAS_CORETYPE=REDACTED_BLAS_KERNEL
export S3P_MARG=ndr16 S3P_NO_MWPM=1 PYTHONDONTWRITEBYTECODE=1
unset PWB_SKEW3R_LIB PWB_PMP_LIB
P=prereg_$REGN; D=$P/pw_s3_${REGN}_FINAL.json
[ -f $D ] && [ -f $P/DESIGN_SHA256 ] || { echo "missing FINAL"; exit 5; }
DSHA=$(cat $P/DESIGN_SHA256)
[ "$(sha256sum $D | cut -d' ' -f1)" = "$DSHA" ] || { echo "FINAL does not match DESIGN_SHA256"; exit 5; }
if [ -d res_c105 ] && [ -n "$(find res_c105 -maxdepth 1 -name '*.jsonl' -print -quit)" ]; then
  [ -f res_c105/DESIGN_SHA ] && [ "$(cat res_c105/DESIGN_SHA)" = "$DSHA" ] || { echo "res_c105/ holds chunks of another registration: refusing"; exit 6; }
fi
mkdir -p res_c105
[ -f res_c105/DESIGN_SHA ] || echo "$DSHA" > res_c105/DESIGN_SHA
[ "$(cat res_c105/DESIGN_SHA)" = "$DSHA" ] || { echo "res_c105/DESIGN_SHA differs: refusing"; exit 6; }
(cd $P && sha256sum -c --quiet ots_freeze/SHA256SUMS) || { echo "freeze package does not match ots_freeze/SHA256SUMS"; exit 7; }
command grep -q "^$DSHA  pw_s3_${REGN}_FINAL.json$" $P/ots_freeze/SHA256SUMS || { echo "ots_freeze/SHA256SUMS does not list this FINAL"; exit 7; }
$PY c105_q/ots_check_c105.py $D $P/ots_freeze/SHA256SUMS $P/ots_freeze/SHA256SUMS.ots || { echo "no OTS stamp of the freeze"; exit 7; }
V=$($PY -c 'import json, sys
d = json.load(open(sys.argv[1])); w = d["watchdog"]
print(d["engine"], int(d["threads"]), d["driver"], int(w["job_maxsec"]), int(w["sample_maxsec"]), int(w["rerun_maxsec"]),
      int(d["nw_per_box"]), int(d["cap_gb"]), " ".join(d["canary_args"]))' $D 2>&1) || { echo "FINAL field missing: $(echo "$V" | tail -1)"; exit 7; }
read -r ENG K DRV JMAX SMAX RMAX NW CAP CANARY <<< "$V"
case "$K/$DRV" in 1/cert_driver.py) ;; [2-9]/thr_driver.py) [ -f thr_driver.py ] && [ -f r2thr.py ] || { echo "thread driver files missing"; exit 7; } ;; *) echo "threads $K with driver $DRV: refusing"; exit 7 ;; esac
[ "$NW" -ge 1 ] 2>/dev/null && [ "$NW" -le 224 ] && [ "$CAP" -ge 1 ] && [ "$CAP" -le 2976 ] && [ "$JMAX" -ge 3600 ] && [ "$SMAX" -ge 0 ] && [ "$RMAX" -ge 0 ] || { echo "bad NW / CAP / watchdog values"; exit 7; }
BOX=${C105_TEST_BOX:-$(curl -s -m 10 -H 'Metadata-Flavor: REDACTED_VENDOR' REDACTED_METADATA_URL)}
[[ "$BOX" =~ ^[A-Za-z0-9-]+$ ]] || { echo "no instance name from the metadata server: refusing"; exit 7; }
LG=res_c105/launch_box$B.log
echo "$(date -u +%FT%TZ) c105_launch B=$B REGN=$REGN box=$BOX NW=$NW CAP=$CAP engine=$ENG threads=$K driver=$DRV watchdog job/sample/rerun=$JMAX/$SMAX/$RMAX s" >> $LG
$PY platform_record.py res_c105/platform_box$B.json || exit 3
$PY v1_replay_r.py $CANARY > res_c105/v1r_box$B.txt || exit 3
$PY platform_record_r2.py res_c105/platform_r2_box$B.json || exit 3
$PY vrun_r2.py T v1_replay_r.py $CANARY > res_c105/v1r2_box$B.txt || exit 3
$PY c105_q/verify_box_c105.py $D "$DSHA" >> $LG 2>&1 || { echo "box file check failed (see $LG)"; exit 3; }
$PY c105_q/box_gates_c105.py $D $P "$BOX" "$B" res_c105 >> $LG 2>&1; bgrc=$?; echo "$(date -u +%FT%TZ) box gates rc=$bgrc" >> $LG
for g in $P/gates_box/$BOX/*.txt $P/gates/*.txt; do
  [ -f "$g" ] && echo "gate file $g sha256 $(sha256sum < "$g" | cut -d' ' -f1) line: $(head -n 1 "$g")" >> $LG
done
$PY c105_q/check_gates_v2.py $D $P --phase all --box "$BOX" >> $LG 2>&1 || { echo "launch gates FAIL on $BOX: refusing (see $LG)"; tail -n 3 $LG; exit 7; }
if [ -f res_c105/jobs_all.txt ]; then
  cmp -s res_c105/jobs_all.txt <($PY c105_q/make_c105_jobs.py $D - 2>> $LG) || { echo "res_c105/jobs_all.txt differs from the FINAL's list: refusing"; exit 4; }
else
  $PY c105_q/make_c105_jobs.py $D res_c105/jobs_all.txt >> $LG 2>&1 || exit 4
fi
[ -f res_c105/jobs_box.txt ] || : > res_c105/jobs_box.txt
echo "$(date -u +%FT%TZ) gates passed, exec scheduler on the fleet queue ($(wc -l < res_c105/jobs_box.txt) lines so far of $(wc -l < res_c105/jobs_all.txt) registered)" >> $LG
exec $PY c105_q/sched_c105.py res_c105/jobs_box.txt "$NW" "$CAP" qec-REDACTED_NAME-c105b$B 20 "$JMAX" "$SMAX" "$RMAX" res_c105/jobs_all.txt
