#!/bin/bash
# kittest_c105_v2.sh = kit/kittest_c105.sh (REDACTED_SHA) with 9 steps (REDACTED_NAME's KITTEST_N 9; REDACTED_NAME M2, structure review M3; REDACTED_NAME
# desk, written by successor REDACTED_NAME): the dealing-order programs of REDACTED_NAME's RULING REDACTED_SHA m5 rule (b) (look_c105_v2.py,
# an_cert_c105_v2.py: flow, an_cert and looks run their v2 tests), REDACTED_NAME's re-home test right after flow, the
# certificate FINAL generator v6 (gen step) and REDACTED_NAME's newest keeper test (keeper step, ONE step):
#   frames  test/test_frames_c105.py         (as v1)
#   queue   test/test_queue_c105.py          (as v1)
#   flow    test/test_cert_flow_c105_v2.py   look_c105_v2.py with assign_c105.py on two fake boxes; the bulk in ledger order
#   rehome  ops/test_rehome_c105_v1.py       REDACTED_NAME's re-home step on the flow's A (REDACTED_NAME M5 condition 6)
#   merge   test/test_merge_c105.py          (as v1)
#   an_cert test/test_an_cert_c105_v2.py     an_cert_c105_v2.py on the flow's records: accepted, every decision reproduced;
#                                            ledger / job-file disagreements, a gap, a reordered ledger, a tampered record,
#                                            a false or early kit log, a missing or malformed go-halt log refused
#   looks   kit/looktest_c105_v2.py --extra  scenarios A-G (G: the straggler) on the TEST frames design
#   gen     kit/test_gen_c105_v6.py          gen_c105_final_v6.py: the v2 programs pinned, time_halt_h required
#   keeper  ops/test_keeper_c105_k6.sh       REDACTED_NAME's keeper test (K105_FILES_v4, the newest list), as ONE step
# The rest is v1:
# kittest_c105.sh: the C-KITTEST harness (REG_q105 Sec. 8 row 16; REDACTED_NAME desk, written by successor REDACTED_NAME): the kit TEST of
# the certificate kit on REDACTED_NAME, every step its own process on the kit's c105_q programs (KIT_DIR), BLAS threads 1:
#   frames  test/test_frames_c105.py      make_c105_jobs.py frames lines and the scheduler's registered() normaliser
#   queue   test/test_queue_c105.py       the fleet queue (assign_c105.py): each job once, release, alien line refused
#   flow    test/test_cert_flow_c105.py   looks and dealing with multi-target records: riderless and adaptive dealing,
#                                         hold-back, the bulk order, a curtailed fail
#   merge   test/test_merge_c105.py       merge_c105.py: truncated and timing-only copies agree, a planted file in sealed/
#                                         never read, a disagreeing copy STOPs (exit 8)
#   an_cert test/test_an_cert_c105.py     an_cert_c105.py on the flow's records: accepted with every kit decision
#                                         reproduced; a gap, a tampered record, a false kit log refused
#   looks   kit/looktest_c105.py --extra  look_c105.py on a TEST frames design: curtailed continue and fail, a planted bad
#                                         copy in res_c105/sealed/ changes nothing, merge + an_cert --kit-log agree
#   gen     kit/test_gen_c105_v4.py       the certificate FINAL generator (frames, tree_k10pin) and its refusals
#   keeper  ops/test_keeper_c105_v2.sh    the S2-lite keeper with stub gcloud / ssh, the certificate path included
# Writes OUT_DIR/KITTEST_SUMMARY.txt: "#snapshot sha256=<SNAP_SUMS's sha256>", one "#file sha256=<..> <path>" line per
# program and test run, then "step<TAB>rc<TAB>ok|FAIL" per step and "KITTEST <n_ok>/<n> ok". Before any step, every
# c105_q file that SNAP_SUMS lists must be in KIT_DIR at that sha256 (the host00 gate runs on the frozen snapshot's code).
# usage: kit/kittest_c105_v2.sh KIT_DIR SNAP_SUMS OUT_DIR     (OUT_DIR must not exist; the only folder written)
set -u
KIT=${1:?kit c105_q dir}; SS=${2:?snapshot SHA256SUMS}; OUT=${3:?outdir}
MB=REDACTED_PATH/cert105
case "$OUT" in $MB/?*) ;; *) echo "OUT_DIR must be under REDACTED_NAME/cert105"; exit 5 ;; esac
[ -e "$OUT" ] && { echo "$OUT exists"; exit 5; }
mkdir -p "$OUT" || exit 3
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
PY=REDACTED_PATH/venv/bin/python
SUM=$OUT/KITTEST_SUMMARY.txt
bad=$(awk '$2 ~ /^c105_q\// {print $1, $2}' "$SS" | while read -r h p; do
  f=$KIT/${p#c105_q/}; [ -f "$f" ] && [ "$(sha256sum "$f" | cut -d' ' -f1)" = "$h" ] || echo "$p"; done)
[ -z "$bad" ] || { echo "KIT_DIR differs from the snapshot: $bad"; exit 4; }
echo "#snapshot sha256=$(sha256sum "$SS" | cut -d' ' -f1)" > "$SUM"
# the small TEST frames design of the look step (TEST values; chunk 4, edge looks 32/48/64, bulk looks 64/96/128: look-1
# prefixes of 8 and 16 chunks, so that stage 1 leaves them incomplete)
$PY -I -B -c '
import json, sys
T = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
lk = {t: [{"j": j + 1, "n": n, "chunks": n // 4, "c": c} for j, (n, c) in
          enumerate(([64, 2], [96, 5], [128, 8]) if t == "bulk" else ([32, 1], [48, 3], [64, 5]))] for t in T}
d = {"name": "TEST-NOT-A-REGISTRATION", "kind": "frames", "q": 0.105, "L": 8, "R": 11, "Rm": 11, "mband": 12, "chunk": 4,
     "threads": 3, "engine": "code_r2", "file_prefix": "t105", "seed_base": 9797800000, "seed_step_type": 10000,
     "cap_gb": 100, "types": T, "frames": {"bulk": 32, "L": 16, "R": 16}, "memory_max_gb": {"bulk": 1, "L": 1, "R": 1},
     "looks": lk, "n_max": {t: lk[t][-1]["n"] for t in T}, "n": {t: lk[t][-1]["n"] for t in T}, "levels": "TEST",
     "eps_star": {t: 0.05 if t == "bulk" else 0.1 for t in T}, "alpha_type": 1e-9, "alpha_look": 1e-9 / 3,
     "test_thresholds": True}
json.dump(d, open(sys.argv[1], "x"), indent=1)' "$OUT/looks_design.json" || exit 3
T=$MB/test
E2E=$T/e2e1
for f in "$KIT"/*.py "$KIT"/*.sh $T/test_frames_c105.py $T/test_queue_c105.py $T/test_cert_flow_c105_v2.py $T/test_merge_c105.py \
         $T/test_an_cert_c105_v2.py $MB/kit/looktest_c105_v2.py $MB/kit/test_gen_c105_v6.py $MB/kit/gen_c105_final_v6.py \
         $MB/kit/gen_c105_final_v5.py $MB/ops/test_rehome_c105_v1.py $MB/ops/rehome_c105_v1.sh \
         $MB/ops/test_keeper_c105_k6.sh $MB/ops/c105_keeper_v6.sh $0; do
  echo "#file sha256=$(sha256sum "$f" | cut -d' ' -f1) $f" >> "$SUM"
done
n=0; nok=0
step() {  # step NAME CMD...: run, record rc
  local name=$1; shift
  "$@" > "$OUT/$name.out" 2>&1; local rc=$?
  n=$((n + 1)); [ $rc = 0 ] && nok=$((nok + 1))
  printf '%s\t%s\t%s\n' "$name" "$rc" "$([ $rc = 0 ] && echo ok || echo FAIL)" | tee -a "$SUM"
}
step frames  $PY -I -B $T/test_frames_c105.py "$KIT" "$OUT/frames"
step queue   $PY -I -B $T/test_queue_c105.py "$KIT" "$OUT/queue"
step flow    $PY -I -B $T/test_cert_flow_c105_v2.py "$KIT" "$OUT/flow"
step rehome  $PY -I -B $MB/ops/test_rehome_c105_v1.py "$KIT" "$OUT/flow/A" "$OUT/rehome"
step merge   $PY -I -B $T/test_merge_c105.py "$KIT" "$E2E" "$OUT/merge"
step an_cert $PY -I -B $T/test_an_cert_c105_v2.py "$KIT" "$OUT/flow/A" "$OUT/an_cert"
step looks   $PY -I -B $MB/kit/looktest_c105_v2.py "$OUT/looks_design.json" "$KIT" "$OUT/looks" --extra --stages 4
step gen     $PY -I -B $MB/kit/test_gen_c105_v6.py "$OUT/gen"
step keeper  bash $MB/ops/test_keeper_c105_k6.sh "$KIT" "$OUT/keeper"
echo "KITTEST $nok/$n ok" | tee -a "$SUM"
[ "$nok" = "$n" ]
