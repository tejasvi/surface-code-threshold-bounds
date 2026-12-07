#!/bin/bash
# Runs ON a certificate box, in the box base dir (REG_q102_D6_v1 Sec. 8, carried over to q = .103; copy of REDACTED_NAME
# cert_h/box_launch_h.sh for this registration).  Started inside its qrun unit under the core-h guard by the keeper
# (ops/c103_keeper.sh), as (guard options before --run: everything after --run is the command)
#   QRUN_CORES=8 QRUN_MEM_GB=16 fleet/qrun.sh REDACTED_NAME c103 'cd cert103 && python3 coreh_guard_v2.py res_q103/guard_box<B>.log CAP --base BASE --every 60 --run -- bash cert_q/box_launch_q.sh B NB NW'
# (the chunk jobs run in their own scopes, outside the qrun unit's cgroup; the guard meters them as descendants)
# Gates, all of which must pass: the frozen registration == prereg_q103/FINAL_SHA256; res_q103/ empty or of this
# registration; prereg_q103/ots_final/ (SHA256SUMS of the FINAL package verified, its OTS stamp present and for exactly
# that file); the launch-gate package prereg_q103/gates/ (SHA256SUMS verified, its OTS stamp, V1-final passing
# check_v1final_q.py, V6 PASS, the driver gate DRV_GATE PASS (resume equivalence; under code_r2 also driver equivalence
# with post3r2.py, 21/21), under code_r2 the stall gate STALL_GATE with "code_r2 allowed: yes", ENGINE_SELECTED.json of this registration with a registered engine: nd_kw_c with V1e PASS, or
# code_r2 with REDACTED_NAME's R1-R5 report PASS, and its per-type memory_max_gb_by_type from the driver gate's per-type peaks);
# platform record(s) and V1 canaries of the engine (cert_q/verify_box_q.py).  Memory (REDACTED_NAME's per-type rule): each chunk
# job's MemoryMax is its type's cap, and the scheduler keeps the sum of MemoryMax <= 2650 GiB per box.  Then
# the deterministic job list, this box's share (line number mod NB == B) and the scheduler (cert_q/sched_q.py: one scope
# per chunk job with its type's MemoryMax, at most NW jobs, sum of MemoryMax <= 2650 GiB; NW <= the largest per-type
# nw_by_type, so that a phase of type t runs min(NW, floor(2650 / its cap)) jobs).  Idempotent after a reboot or
# preemption.
# usage: box_launch_q.sh B NB NW
set -u
B=$1; NB=$2; NW=$3
W=$(cd "$(dirname "$0")/.." && pwd)
cd "$W" || exit 2
PY=REDACTED_PATH/venv-box/bin/python
[ -x "$PY" ] || PY=REDACTED_PATH/venv/bin/python     # host00 (TEST); gated by the platform check
PY="$PY -I -B"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 OPENBLAS_CORETYPE=REDACTED_BLAS_KERNEL
export S3P_MARG=ndr16 S3P_NO_MWPM=1 PYTHONDONTWRITEBYTECODE=1
unset PWB_SKEW3R_LIB PWB_PMP_LIB
P=prereg_q103; REG=$P/pw_s3_q103_FINAL.json; G=$P/gates
[ -f $REG ] && [ -f $P/FINAL_SHA256 ] || { echo "missing frozen registration"; exit 5; }
FSHA=$(cat $P/FINAL_SHA256)
[ "$(sha256sum $REG | cut -d' ' -f1)" = "$FSHA" ] || { echo "registration does not match FINAL_SHA256"; exit 5; }
if [ -d res_q103 ] && [ -n "$(find res_q103 -maxdepth 1 -name 'cert_*.jsonl' -print -quit)" ]; then
  [ -f res_q103/REGISTRATION_SHA ] && [ "$(cat res_q103/REGISTRATION_SHA)" = "$FSHA" ] || { echo "res_q103/ holds chunks of another registration: refusing"; exit 6; }
fi
mkdir -p res_q103
[ -f res_q103/REGISTRATION_SHA ] || echo "$FSHA" > res_q103/REGISTRATION_SHA
[ "$(cat res_q103/REGISTRATION_SHA)" = "$FSHA" ] || { echo "res_q103/REGISTRATION_SHA differs: refusing"; exit 6; }
(cd $P && sha256sum -c --quiet ots_final/SHA256SUMS) || { echo "FINAL package does not match ots_final/SHA256SUMS"; exit 7; }
command grep -q "  pw_s3_q103_FINAL.json$" $P/ots_final/SHA256SUMS || { echo "ots_final/SHA256SUMS does not list the registration"; exit 7; }
$PY cert_q/ots_check_q.py $REG $P/ots_final/SHA256SUMS $P/ots_final/SHA256SUMS.ots || { echo "no OTS stamp of the FINAL package"; exit 7; }
for f in V1FINAL_OK ENGINE_SELECTED.json V6_GATE.txt DRV_GATE.txt SHA256SUMS SHA256SUMS.ots; do [ -s $G/$f ] || { echo "launch gate file $G/$f missing"; exit 7; }; done
(cd $G && sha256sum -c --quiet SHA256SUMS) || { echo "launch gate package does not match its SHA256SUMS"; exit 7; }
for f in V1FINAL_OK ENGINE_SELECTED.json V6_GATE.txt DRV_GATE.txt; do command grep -q "  $f$" $G/SHA256SUMS || { echo "gates/SHA256SUMS does not list $f"; exit 7; }; done
$PY cert_q/ots_check_q.py $REG $G/SHA256SUMS $G/SHA256SUMS.ots || { echo "no OTS stamp of the launch-gate package"; exit 7; }
ENG=$($PY - $REG $G/ENGINE_SELECTED.json "$FSHA" $G/DRV_GATE.txt <<'PYEOF'
import json, sys
reg, e = json.load(open(sys.argv[1])), json.load(open(sys.argv[2]))
assert e["registration_sha256"] == sys.argv[3] and e["engine"] in reg["engines"], e
assert e["engine"] != "nd_kw_c" or e["v1e"] == "PASS", "ENGINE nd_kw_c needs V1e PASS"
assert e["engine"] != "code_r2" or e["r1r5"] == "PASS", "ENGINE code_r2 needs REDACTED_NAME's R1-R5 PASS"
mt = {t: int(v) for t, v in e["memory_max_gb_by_type"].items()}
assert sorted(mt) == sorted(reg["types"]) and all(1 <= v <= 2650 for v in mt.values()), "memory_max_gb_by_type"
drv = open(sys.argv[4]).read().strip().splitlines()[-1]
per = dict((x.split(":")[0], int(x.split(":")[1].split("/")[1])) for x in drv.split("; per type ")[1].rsplit(":", 1)[0].split())
assert per == mt and int(e["memory_max_gb"]) == max(mt.values()), (per, mt, e["memory_max_gb"])
nw = {t: int(v) for t, v in e["nw_by_type"].items()}
assert nw == {t: min(192, 2650 // v) for t, v in mt.items()}, ("nw_by_type", nw)
print(e["engine"], max(mt.values()), max(nw.values()), ",".join(f"{t}:{mt[t]}" for t in reg["types"]))
PYEOF
) || { echo "ENGINE_SELECTED.json is not valid for this registration (or its per-type caps differ from the driver gate)"; exit 7; }
read -r ENG MEM NWMAX MEMT <<< "$ENG"
[ "$NW" -ge 1 ] 2>/dev/null && [ "$NW" -le "$NWMAX" ] || { echo "NW $NW not in 1..$NWMAX (the largest per-type nw_by_type): refusing"; exit 7; }
command grep -q "engine $ENG: 21/21 .* PASS$" $G/V6_GATE.txt || { echo "V6 gate not PASS with engine $ENG"; exit 7; }
tail -1 $G/DRV_GATE.txt | command grep -q "engine $ENG: .*resume 2/2, .* memory_max_gb $MEM, NW [0-9]*; per type .*: PASS$" || { echo "driver gate not PASS with engine $ENG and memory_max_gb $MEM"; exit 7; }
[ $ENG = nd_kw_c ] || tail -1 $G/DRV_GATE.txt | command grep -q "equivalence 21/21," || { echo "code_r2 driver equivalence not 21/21"; exit 7; }
case $ENG in
  nd_kw_c) [ -s $G/V1E_GATE.txt ] && command grep -q "  V1E_GATE.txt$" $G/SHA256SUMS && command grep -q ': PASS$' $G/V1E_GATE.txt || { echo "V1e gate not PASS"; exit 7; } ;;
  code_r2) command grep -q "  R1R5_REPORT" $G/SHA256SUMS || { echo "REDACTED_NAME's R1-R5 report missing from the gates"; exit 7; }
           command grep -q "  STALL_GATE.txt$" $G/SHA256SUMS && tail -1 $G/STALL_GATE.txt | command grep -q "code_r2 allowed: yes$" || { echo "stall gate does not allow code_r2"; exit 7; } ;;
esac
$PY cert_q/check_v1final_q.py $REG $G/V1FINAL_OK || exit 7
echo "$(date -u +%FT%TZ) box_launch_q B=$B NB=$NB NW=$NW engine=$ENG memory_max_gb=$MEM by type $MEMT" >> res_q103/launch_box$B.log
$PY platform_record.py res_q103/platform_box$B.json || exit 3
$PY v1_replay_r.py 0.102 8 15 15 16 60 777 > res_q103/v1r_box$B.txt || exit 3
R2PLAT=""
case $ENG in
  nd_kw_c) $PY vrun_c.py T v1_replay_r.py 0.102 8 15 15 16 60 777 > res_q103/v1rc_box$B.txt || exit 3 ;;
  code_r2) $PY platform_record_r2.py res_q103/platform_r2_box$B.json || exit 3
           $PY vrun_r2.py T v1_replay_r.py 0.102 8 15 15 16 60 777 > res_q103/v1r2_box$B.txt || exit 3
           R2PLAT=res_q103/platform_r2_box$B.json ;;
esac
$PY cert_q/verify_box_q.py $REG res_q103/platform_box$B.json res_q103 "$B" "$FSHA" $ENG $R2PLAT || exit 3
$PY cert_q/make_cert_jobs_q.py $REG $G/ENGINE_SELECTED.json res_q103/jobs_all.txt || exit 4
awk -v b=$B -v nb=$NB '(NR - 1) % nb == b' res_q103/jobs_all.txt > res_q103/jobs_box$B.txt
echo "$(date -u +%FT%TZ) gate passed, exec scheduler ($(wc -l < res_q103/jobs_box$B.txt) chunks)" >> res_q103/launch_box$B.log
exec $PY cert_q/sched_q.py res_q103/jobs_box$B.txt "$NW" 2650 qec-REDACTED_NAME-c103b$B 20
