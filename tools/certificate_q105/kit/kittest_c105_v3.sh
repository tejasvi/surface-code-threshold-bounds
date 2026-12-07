#!/bin/bash
# kittest_c105_v3.sh = kit/kittest_c105_v2.sh (REDACTED_SHA) with REDACTED_NAME's list as an argument (KEEPER_LIST, its final
# K105_FILES_v<N>.sha256): the keeper test ops/test_keeper_c105_k<N>.sh, the keeper ops/c105_keeper_v<N>.sh, the re-home test
# ops/test_rehome_c105_v<N>.py and the re-home step ops/rehome_c105_v<N>.sh are the list's (exactly one each, each at the list's
# sha256, else exit 4 before any step); the keeper step runs as ONE step under its own guard, step cap 0.15 core-h (REDACTED_NAME's word;
# k8 measured 0.084); the an_cert step runs test/test_an_cert_c105_v3.py (REDACTED_NAME's count check in an_cert_c105_v2.py). Still 9
# steps (KITTEST_N 9); the summary also holds a "#file" line for KEEPER_LIST. REDACTED_NAME desk, written by successor REDACTED_NAME. The v2
# text follows (its keeper and re-home names are the list's now).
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
# usage: kit/kittest_c105_v3.sh KIT_DIR SNAP_SUMS KEEPER_LIST OUT_DIR     (OUT_DIR must not exist; the only folder written)
set -u
KIT=${1:?kit c105_q dir}; SS=${2:?snapshot SHA256SUMS}; KL=${3:?keeper list}; OUT=${4:?outdir}
MB=REDACTED_PATH/cert105
case "$OUT" in $MB/?*) ;; *) echo "OUT_DIR must be under REDACTED_NAME/cert105"; exit 5 ;; esac
[ -e "$OUT" ] && { echo "$OUT exists"; exit 5; }
mkdir -p "$OUT" || exit 3
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
GD=REDACTED_PATH/cc50/rung3/shared_tools/coreh_guard_v2_20261023T0655Z/coreh_guard_v2.py
PY=REDACTED_PATH/venv/bin/python
SUM=$OUT/KITTEST_SUMMARY.txt
bad=$(awk '$2 ~ /^c105_q\// {print $1, $2}' "$SS" | while read -r h p; do
  f=$KIT/${p#c105_q/}; [ -f "$f" ] && [ "$(sha256sum "$f" | cut -d' ' -f1)" = "$h" ] || echo "$p"; done)
[ -z "$bad" ] || { echo "KIT_DIR differs from the snapshot: $bad"; exit 4; }
pick() {  # pick REGEX: the one KEEPER_LIST path matching it, at the list's sha256
  local m; m=$(awk -v r="$1" '$2 ~ r' "$KL")
  [ "$(echo "$m" | awk 'NF' | wc -l)" = 1 ] && [ "$(sha256sum < "$(echo "$m" | awk '{print $2}')" | cut -d' ' -f1)" = "$(echo "$m" | awk '{print $1}')" ] || return 1
  echo "$m" | awk '{print $2}'
}
KTEST=$(pick '/ops/test_keeper_c105_k[0-9]+[.]sh$') && KEEPER=$(pick '/ops/c105_keeper_v[0-9]+[.]sh$') && \
  RHTEST=$(pick '/ops/test_rehome_c105_v[0-9]+[.]py$') && RHSH=$(pick '/ops/rehome_c105_v[0-9]+[.]sh$') || \
  { echo "KEEPER_LIST: the keeper test, keeper, re-home test or re-home step is not there exactly once at its sha256"; exit 4; }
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
         $T/test_an_cert_c105_v3.py $MB/kit/looktest_c105_v2.py $MB/kit/test_gen_c105_v6.py $MB/kit/gen_c105_final_v6.py \
         $MB/kit/gen_c105_final_v5.py $RHTEST $RHSH $KTEST $KEEPER $GD "$(cd "$(dirname "$KL")" && pwd -P)/$(basename "$KL")" $0; do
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
step rehome  $PY -I -B $RHTEST "$KIT" "$OUT/flow/A" "$OUT/rehome"
step merge   $PY -I -B $T/test_merge_c105.py "$KIT" "$E2E" "$OUT/merge"
step an_cert $PY -I -B $T/test_an_cert_c105_v3.py "$KIT" "$OUT/flow/A" "$OUT/an_cert"
step looks   $PY -I -B $MB/kit/looktest_c105_v2.py "$OUT/looks_design.json" "$KIT" "$OUT/looks" --extra --stages 4
step gen     $PY -I -B $MB/kit/test_gen_c105_v6.py "$OUT/gen"
step keeper  $PY -I -B $GD "$OUT/keeper.guard.log" 0.15 --run -- bash $KTEST "$KIT" "$OUT/keeper"
echo "KITTEST $nok/$n ok" | tee -a "$SUM"
[ "$nok" = "$n" ]
