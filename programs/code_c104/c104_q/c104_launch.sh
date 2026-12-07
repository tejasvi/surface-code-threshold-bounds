#!/bin/bash
# q = .104 certificate launcher (REDACTED_NAME's REG_q104 Sec. 4-6 and 8; the Stage 2 launcher s2_q/s2_launch.sh (code_s2) with
# the certificate's FINAL JSON, its one geometry, its per-type looks and its launch-gate list).  Runs ON a box, in the box
# base dir, inside its qrun unit under the core-h guard, started by the keeper (ops/c104_keeper.sh) as (guard options
# before --run)
#   QRUN_CORES=8 QRUN_MEM_GB=16 fleet/qrun.sh REDACTED_NAME c104 'cd c104 && python3 coreh_guard_v2.py res_c104/guard_box<B>.log CAP --base BASE --every 60 --run -- bash c104_q/c104_launch.sh B NB c104'
# (the chunk jobs run in their own scopes, outside the qrun unit's cgroup; the guard meters them as descendants).
# Refuses (nothing launched) unless, in order: the FINAL JSON == prereg_c104/DESIGN_SHA256; res_c104/ empty or of this
# registration (res_c104/DESIGN_SHA); the freeze package prereg_c104/ots_freeze/SHA256SUMS verified and listing this
# FINAL, its OTS stamp present and for exactly that file (c104_q/ots_check_c104.py); PHASE the FINAL's one phase c104;
# the FINAL's engine code_r2, threads and driver, watchdog values, NW and the per-type looks; the box's platform records
# and V1 canaries made here (res_c104/); every registered box file at its sha256 and the FINAL's MemoryMax of each type
# equal to the frozen C-G6@L verdict (c104_q/verify_box_c104.py); the box-scope gate verdicts C-PINS, C-PLAT and C-CAN
# written for THIS box (c104_q/box_gates_c104.py into prereg_c104/gates_box/<box>/, the box name read from the metadata
# server), each gate file's sha256 and line logged in res_c104/launch_box<B>.log; and EVERY launch gate of the frozen
# list passing (c104_q/check_gates_v2.py FINAL prereg_c104 --phase all --box <box>: the 21 gates of REG_q104 Sec. 8 in
# REDACTED_NAME's launch_gates_q104.json, run gates by their FINAL sha256, box gates by their lines; REG Sec. 8: "REDACTED_NAME's
# launcher refuses to start unless EVERY entry below has its PASS file").  Then the job list in the fixed launch order
# and this box's share (c104_q/make_c104_jobs.py) and the scheduler (c104_q/sched_c104.py: one scope per chunk job with
# its type's MemoryMax, raised on reruns; at most NW jobs and the sum of MemoryMax <= 2650 GiB; the watchdogs; the stall
# line and STALL_LIMIT; the kit-fault stop; the keeper's look decisions in res_c104/looks/ with each type's look
# boundaries from the FINAL: hold-back, stop-on-accept, the futility stop).  Idempotent after a reboot or preemption
# (every gate is re-run at every launch).
# usage: c104_launch.sh B NB PHASE      (PHASE = c104)
set -u
B=$1; NB=$2; PHASE=$3
W=$(cd "$(dirname "$0")/.." && pwd)
cd "$W" || exit 2
PY=REDACTED_PATH/venv-box/bin/python
[ -x "$PY" ] || PY=REDACTED_PATH/venv/bin/python     # host00 (TEST); gated by C-PLAT
PY="$PY -I -B"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 OPENBLAS_CORETYPE=REDACTED_BLAS_KERNEL
export S3P_MARG=ndr16 S3P_NO_MWPM=1 PYTHONDONTWRITEBYTECODE=1
unset PWB_SKEW3R_LIB PWB_PMP_LIB
P=prereg_c104; D=$P/pw_s3_c104_FINAL.json
case "$B/$NB" in *[!0-9/]*|/*|*/) echo "bad B NB"; exit 2 ;; esac
[ "$B" -lt "$NB" ] || { echo "B >= NB"; exit 2; }
[ -f $D ] && [ -f $P/DESIGN_SHA256 ] || { echo "missing FINAL"; exit 5; }
DSHA=$(cat $P/DESIGN_SHA256)
[ "$(sha256sum $D | cut -d' ' -f1)" = "$DSHA" ] || { echo "FINAL does not match DESIGN_SHA256"; exit 5; }
if [ -d res_c104 ] && [ -n "$(find res_c104 -maxdepth 1 -name 'c104_*.jsonl' -print -quit)" ]; then
  [ -f res_c104/DESIGN_SHA ] && [ "$(cat res_c104/DESIGN_SHA)" = "$DSHA" ] || { echo "res_c104/ holds chunks of another registration: refusing"; exit 6; }
fi
mkdir -p res_c104 res_c104/looks
[ -f res_c104/DESIGN_SHA ] || echo "$DSHA" > res_c104/DESIGN_SHA
[ "$(cat res_c104/DESIGN_SHA)" = "$DSHA" ] || { echo "res_c104/DESIGN_SHA differs: refusing"; exit 6; }
(cd $P && sha256sum -c --quiet ots_freeze/SHA256SUMS) || { echo "freeze package does not match ots_freeze/SHA256SUMS"; exit 7; }
command grep -q "^$DSHA  pw_s3_c104_FINAL.json$" $P/ots_freeze/SHA256SUMS || { echo "ots_freeze/SHA256SUMS does not list this FINAL"; exit 7; }
$PY c104_q/ots_check_c104.py $D $P/ots_freeze/SHA256SUMS $P/ots_freeze/SHA256SUMS.ots || { echo "no OTS stamp of the freeze"; exit 7; }
V=$($PY -c 'import json, sys
d = json.load(open(sys.argv[1])); w = d["watchdog"]
assert d["phases"] == ["c104"] and sys.argv[2] == "c104", "phase " + sys.argv[2] + " is not the FINAL'"'"'s one phase c104"
ch = int(d["chunk"])
lk = []
for t in d["types"]:
    m = [int(x["chunks"]) for x in d["looks"][t]]
    assert [int(x["j"]) for x in d["looks"][t]] == [1, 2, 3] and m == sorted(m) and m[-1] * ch == int(d["n_max"][t]), (t, m)
    lk.append(t + "=" + ",".join(str(x) for x in m))
print(d["engine"], int(d["threads"]), d["driver"], int(w["job_maxsec"]), int(w["sample_maxsec"]), int(w["rerun_maxsec"]),
      int(d["nw_per_box"]), ";".join(lk))' $D "$PHASE" 2>&1) || { echo "FINAL field missing or phase $PHASE unknown: $(echo "$V" | tail -1)"; exit 7; }
read -r ENG K DRV JMAX SMAX RMAX NW LOOK <<< "$V"
[ "$ENG" = code_r2 ] || { echo "engine $ENG is not code_r2"; exit 7; }
case "$K/$DRV" in 1/cert_driver.py) ;; [2-9]/thr_driver.py) [ -f thr_driver.py ] && [ -f r2thr.py ] || { echo "thread driver files missing"; exit 7; } ;; *) echo "threads $K with driver $DRV: refusing"; exit 7 ;; esac
[ "$NW" -ge 1 ] 2>/dev/null && [ "$NW" -le 192 ] && [ "$JMAX" -ge 3600 ] && [ "$SMAX" -ge 0 ] && [ "$RMAX" -ge 0 ] || { echo "bad NW / watchdog values"; exit 7; }
[[ "$LOOK" =~ ^[A-Za-z0-9]+=[0-9]+,[0-9]+,[0-9]+(\;[A-Za-z0-9]+=[0-9]+,[0-9]+,[0-9]+){6}$ ]] || { echo "bad look boundaries: $LOOK"; exit 7; }
BOX=$(curl -s -m 10 -H 'Metadata-Flavor: REDACTED_VENDOR' REDACTED_METADATA_URL)
[[ "$BOX" =~ ^[A-Za-z0-9-]+$ ]] || { echo "no instance name from the metadata server: refusing"; exit 7; }
LG=res_c104/launch_box$B.log
echo "$(date -u +%FT%TZ) c104_launch B=$B NB=$NB PHASE=$PHASE box=$BOX NW=$NW engine=$ENG threads=$K driver=$DRV watchdog job/sample/rerun=$JMAX/$SMAX/$RMAX s looks=$LOOK" >> $LG
$PY platform_record.py res_c104/platform_box$B.json || exit 3
$PY v1_replay_r.py 0.102 8 15 15 16 60 777 > res_c104/v1r_box$B.txt || exit 3
$PY platform_record_r2.py res_c104/platform_r2_box$B.json || exit 3
$PY vrun_r2.py T v1_replay_r.py 0.102 8 15 15 16 60 777 > res_c104/v1r2_box$B.txt || exit 3
$PY c104_q/verify_box_c104.py $D "$DSHA" >> $LG 2>&1 || { echo "box file check failed (see $LG)"; exit 3; }
$PY c104_q/box_gates_c104.py $D $P "$BOX" "$B" res_c104 >> $LG 2>&1; bgrc=$?; echo "$(date -u +%FT%TZ) box gates rc=$bgrc" >> $LG
for g in $P/gates_box/$BOX/C-PINS.txt $P/gates_box/$BOX/C-PLAT.txt $P/gates_box/$BOX/C-CAN.txt $P/gates/*.txt; do
  [ -f "$g" ] && echo "gate file $g sha256 $(sha256sum < "$g" | cut -d' ' -f1) line: $(head -n 1 "$g")" >> $LG
done
$PY c104_q/check_gates_v2.py $D $P --phase all --box "$BOX" >> $LG 2>&1 || { echo "launch gates FAIL on $BOX: refusing (see $LG)"; tail -n 3 $LG; exit 7; }
$PY c104_q/make_c104_jobs.py $D res_c104/jobs_all_$PHASE.txt $NB $B res_c104/jobs_box${B}_$PHASE.txt >> $LG 2>&1 || exit 4
echo "$(date -u +%FT%TZ) gates passed, exec scheduler ($(wc -l < res_c104/jobs_box${B}_$PHASE.txt) chunks)" >> $LG
exec $PY c104_q/sched_c104.py res_c104/jobs_box${B}_$PHASE.txt "$NW" 2650 qec-REDACTED_NAME-c104b$B 20 "$JMAX" "$SMAX" "$RMAX" "$LOOK"
