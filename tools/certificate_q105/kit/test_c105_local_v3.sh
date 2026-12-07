#!/bin/bash
# v3: test_c105_local_v2.sh with the generator v3 and the kit manifest builder v2 (19 main-side programs).
# Local end-to-end test of the q = .105 kit, v2 (REDACTED_NAME, REDACTED_NAME/cert105; kit/test_c105_local.sh REDACTED_SHA with the generator
# v2 and the C2 freeze chain) on the host00, TEST registration t105: the real generator, launcher, box gates, scheduler,
# fleet queue and the k8f engine's driver at a tiny geometry (q 0.105, (8, 11), types bulk 6 chunks, L0 2, R0 2 of 3
# samples; K = 3 window threads in one core's quota; no systemd scopes).
#  1. platform references and the V1 canary shas made here from the k8f tree (TEST stand-ins for the M4 records);
#  2. a TEST gate list with its pre-freeze verdicts (T-SEED, T-G6@<type>) and the box-scope T-PINS, T-PLAT, T-CAN;
#  3. kit/gen_c105_final_v3.py t105 --test RUN, and a TEST marker in place of the OTS stamp;
#  4. the box files copied to the fake box base RUN/W (what sync_to_box_c105.sh copies);
#  5. c105_launch.sh 0 t105 in RUN/W, with this script as the keeper: status pulled, assign_c105.py, job file pushed,
#     QUEUE_CLOSED pushed once the box has read every line;
#  6. checks: the launcher's gates passed and its scheduler exited 0; 10 chunk files of 3 complete records; every record
#     of the registered q, L, R, type, seed and eng; the three box gate verdicts PASS; the FINAL's main_programs and
#     generator entries;
#  7. the C2 freeze chain on this run's snapshot: ops/make_kit_manifest_c2_v2.py, then ops/freeze_c2.py with a TEST marker
#     (--test: ots=test, which the registered form never accepts), with a synthetic OTS header of the manifest's digest
#     (PASS ots=ok, in the form of REDACTED_NAME's regex), with a header of another digest (FAIL), on a manifest whose listed
#     sha256 differs from its file (FAIL), and with the TEST marker without --test (FAIL). The synthetic header is test
#     data only: no proof, no outward call.
# usage: kit/test_c105_local_v3.sh RUN        (RUN must not exist; run it under the guard in one lane job)
set -u
RUN=${1:?run dir}
[ -e "$RUN" ] && { echo "$RUN exists"; exit 5; }
KITD=$(cd "$(dirname "$0")" && pwd)
MB=$(cd "$KITD/.." && pwd)
PY=REDACTED_PATH/venv/bin/python
TREE=REDACTED_PATH/kopt/k8/tree_selinv_k8f
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 OPENBLAS_CORETYPE=REDACTED_BLAS_KERNEL
export S3P_MARG=ndr16 S3P_NO_MWPM=1 PYTHONDONTWRITEBYTECODE=1
mkdir -p "$RUN/gates" "$RUN/canary" "$RUN/platform" "$RUN/queue" "$RUN/runs/machine00/res_c105" || exit 3
fails=0
check() { if eval "$2"; then echo "PASS $1"; else echo "FAIL $1"; fails=$((fails + 1)); fi; }
# 1. platform references and canary shas
(cd "$RUN/platform" && $PY -I -B $TREE/platform_record.py platform_ref.json && $PY -I -B $TREE/platform_record_r2.py platform_r2_ref.json) || { echo "platform records failed"; exit 3; }
(cd "$RUN/canary" && $PY -I -B $TREE/v1_replay_r.py 0.102 8 15 15 16 60 777 > v1r.txt && $PY -I -B $TREE/vrun_r2.py T $TREE/v1_replay_r.py 0.102 8 15 15 16 60 777 > v1r2.txt) || { echo "canary failed"; exit 3; }
$PY -I -c 'import json, hashlib, sys
d = sys.argv[1]
s = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
json.dump({"v1_replay_r.py": s(d + "/v1r.txt"), "v1_replay_r.py@code_r2": s(d + "/v1r2.txt")}, open(d + "/canary_sha256.json", "w"))' "$RUN/canary"
# 2. the TEST gate list and its verdicts
$PY -I - "$RUN/gates" <<'PYEOF'
import json, sys
G = sys.argv[1]
def gate(name, file, scope, pat):
    return {"name": name, "file": file, "phase": "pre", "scope": scope, "line": "first", "pass": pat,
            "source": f"TEST list: {name}"}
L = [gate("T-SEED", "gates/T-SEED.txt", "run", r"^PASS T-SEED .*$")]
L += [gate(f"T-G6@{t}", f"gates/T-G6@{t}.txt", "run", r"^PASS T-G6 q=0\.105 type=" + t + r" L=8 R=11 eng=code_r2 K=3 memorymax=\d+$")
      for t in ("bulk", "L0", "R0")]
L += [gate(f"T-{n}", "gates_box/{box}/T-" + n + ".txt", "box", r"^PASS T-" + n + r" box=.*$") for n in ("PINS", "PLAT", "CAN")]
json.dump(L, open(f"{G}/launch_gates_TEST.json", "w"), indent=1)
open(f"{G}/T-SEED.txt", "w").write("PASS T-SEED seeds 9797600000 + 10000 x type + chunk, all distinct (TEST)\n")
for t in ("bulk", "L0", "R0"):
    open(f"{G}/T-G6@{t}.txt", "w").write(f"PASS T-G6 q=0.105 type={t} L=8 R=11 eng=code_r2 K=3 memorymax=2\n")
PYEOF
# 3. the generator (with TEST halt values) and the TEST stamp
$PY -I -c 'import json, sys
json.dump({"price": 2.329, "[internal cost accounting omitted]": 0, "[internal cost accounting omitted]": 100, "[internal cost accounting omitted]": 0, "[internal cost accounting omitted]": 0, "[internal cost accounting omitted]": 200,
           "fail_safe": {"box_age_s": 3600, "tokens_warn_s": 8100, "tokens_age_s": 16200, "tokens_launch_s": 1800},
           "text": "TEST values"}, open(sys.argv[1], "w"))' "$RUN/halt_test.json"
$PY -I -B "$KITD/gen_c105_final_v3.py" t105 --test "$RUN" > "$RUN/gen.out" 2>&1 || { echo "generator failed"; tail -3 "$RUN/gen.out"; exit 3; }
tail -2 "$RUN/gen.out"
P=$RUN/W/prereg_t105
echo "TEST-NOT-STAMPED $(sha256sum < $P/ots_freeze/SHA256SUMS | cut -d' ' -f1)" > $P/ots_freeze/SHA256SUMS.ots
# 4. the box files, as sync_to_box_c105.sh copies them
$PY -I - "$P/pw_s3_t105_FINAL.json" <<'PYEOF' || { echo "box file copy failed"; exit 3; }
import json, os, shutil, sys
d = json.load(open(sys.argv[1]))
for k, (src, dst) in d["box_files"].items():
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    shutil.copy2(src, dst)
PYEOF
# 5. launch, with this script as the keeper
$PY -I -B "$KITD/c105_q/make_c105_jobs.py" "$P/pw_s3_t105_FINAL.json" "$RUN/queue/jobs_all.txt" > /dev/null || exit 3
(cd "$RUN/W" && C105_TEST_BOX=test-box-0 SCHED2_NOSCOPE=1 SCHED_PY=$PY SCHED_STATUS_S=1 exec bash c105_q/c105_launch.sh 0 t105) > "$RUN/launch.out" 2>&1 &
LP=$!
t0=$(date -u +%s)
while kill -0 $LP 2>/dev/null && [ $(( $(date -u +%s) - t0 )) -lt 400 ]; do
  sleep 1
  [ -f "$RUN/W/res_c105/status.json" ] && cp "$RUN/W/res_c105/status.json" "$RUN/runs/machine00/res_c105/status.json"
  $PY -I -B "$KITD/c105_q/assign_c105.py" "$RUN/queue/jobs_all.txt" "$RUN/queue" "$RUN/runs" 4 16 2 600 0 >> "$RUN/keeper.out" 2>&1
  [ -f "$RUN/queue/machine00.jobs" ] && cp "$RUN/queue/machine00.jobs" "$RUN/W/res_c105/jobs_box.txt.new" && mv -- "$RUN/W/res_c105/jobs_box.txt.new" "$RUN/W/res_c105/jobs_box.txt"
  [ -f "$RUN/queue/machine00.closed" ] && touch "$RUN/W/res_c105/QUEUE_CLOSED"
done
wait $LP; lrc=$?
echo "launcher exit $lrc after $(( $(date -u +%s) - t0 )) s"
tail -n 3 "$RUN/launch.out"
# 6. checks
check "launcher gates passed and the scheduler exited 0" "[ $lrc = 0 ] && command grep -q 'gates passed, exec scheduler' $RUN/W/res_c105/launch_machine00.log"
n=$(ls $RUN/W/res_c105/t105_*.jsonl 2>/dev/null | wc -l)
check "10 chunk files of 3 complete records" "[ $n = 10 ] && [ \$(cat $RUN/W/res_c105/t105_*.jsonl | wc -l) = 30 ]"
$PY -I - "$RUN/W/res_c105" > "$RUN/records_check.out" <<'PYEOF'
import glob, json, os, sys
d = sys.argv[1]
ok = True
idx = {"bulk": 0, "L0": 1, "R0": 2}
for p in sorted(glob.glob(d + "/t105_*_L8_R11_c*.jsonl")):
    t, c = os.path.basename(p).split("_")[1], int(p.rsplit("_c", 1)[1][:-6])
    for s, line in enumerate(open(p)):
        r = json.loads(line)
        good = (r["q"] == 0.105 and r["L"] == 8 and r["R"] == 11 and r["type"] == t and r["s"] == s and r["eng"] == "code_r2"
                and r["seed"] == 9797600000 + 10000 * idx[t] + c and "flag" in r and "long" in r and "c0sha" in r)
        ok &= good
print("RECORDS OK" if ok else "RECORDS BAD")
PYEOF
check "every record of the registered q, L, R, type, seed, s and eng" "command grep -q 'RECORDS OK' $RUN/records_check.out"
check "box gate verdicts T-PINS, T-PLAT, T-CAN PASS" "command grep -q '^PASS T-PINS' $P/gates_box/test-box-0/T-PINS.txt && command grep -q '^PASS T-PLAT' $P/gates_box/test-box-0/T-PLAT.txt && command grep -q '^PASS T-CAN' $P/gates_box/test-box-0/T-CAN.txt"
check "the queue dealt all 10 jobs once and closed" "[ \$(wc -l < $RUN/queue/assigned.txt) = 10 ] && [ -f $RUN/queue/machine00.closed ]"
$PY -I - "$P/pw_s3_t105_FINAL.json" "$KITD" > "$RUN/final_fields.out" <<'PYEOF'
import hashlib, json, sys
d, k = json.load(open(sys.argv[1])), sys.argv[2]
s = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
mp = d.get("main_programs", {})
ok = (sorted(mp) == ["c105_q/assign_c105.py", "c105_q/make_c105_jobs.py", "c105_q/merge_c105.py"]
      and all(mp[f] == s(k + "/" + f) for f in mp) and d.get("generator", {}).get("sha256") == s(k + "/gen_c105_final_v3.py")
      and d["halt"]["[internal cost accounting omitted]"] == 100 and d["halt"]["fail_safe"]["[internal cost accounting omitted]"] == 1800
      and d["halt"]["source"]["file"] == "reg/halt_test.json")
print("FINAL FIELDS OK" if ok else "FINAL FIELDS BAD")
PYEOF
check "the FINAL's main_programs, generator and halt entries" "command grep -q 'FINAL FIELDS OK' $RUN/final_fields.out"
# 7. the C2 freeze chain on this run's snapshot (TEST data only)
mkdir -p "$RUN/platk" "$RUN/km" && cp "$RUN/platform/platform_ref.json" "$RUN/platform/platform_r2_ref.json" "$RUN/canary/canary_sha256.json" "$RUN/platk/" || exit 3
echo "TEST design text (not REDACTED_NAME's design)" > "$RUN/design_test.md"
KM=$RUN/km/SHA256SUMS_test_kit.txt
$PY -I -B "$MB/ops/make_kit_manifest_c2_v2.py" "$RUN/code_t105" "$RUN/platk" "$KM" > "$RUN/km.out" 2>&1
check "kit manifest made (1 + 19 + 3 lines)" "[ -f $KM ] && [ \$(wc -l < $KM) = 23 ]"
echo "TEST-NOT-STAMPED $(sha256sum < $KM | cut -d' ' -f1)" > "$RUN/km/marker.txt"
$PY -I - "$KM" "$RUN/km" <<'PYEOF'
import hashlib, sys
km, d = sys.argv[1], sys.argv[2]
M = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94"
h = hashlib.sha256(open(km, "rb").read()).digest()
open(d + "/synthetic_ok.ots", "wb").write(M + b"\x01\x08" + h + b"TEST synthetic header, not a proof")
open(d + "/synthetic_bad.ots", "wb").write(M + b"\x01\x08" + bytes(32) + b"TEST synthetic header, not a proof")
rows = open(km).read().split("\n")[:-1]
rows[1] = "0" * 64 + rows[1][64:]
open(d + "/changed_kit.txt", "w").write("\n".join(rows) + "\n")
h2 = hashlib.sha256(open(d + "/changed_kit.txt", "rb").read()).digest()
open(d + "/changed_ok.ots", "wb").write(M + b"\x01\x08" + h2 + b"TEST synthetic header, not a proof")
PYEOF
K8=$(sha256sum < $KM | cut -c1-8); D8=$(sha256sum < $RUN/design_test.md | cut -c1-8)
$PY -I -B "$MB/ops/freeze_c2.py" "$RUN/fz1" "$KM" "$RUN/km/marker.txt" "$RUN/design_test.md" --test > /dev/null 2>&1; r1=$?
$PY -I -B "$MB/ops/freeze_c2.py" "$RUN/fz2" "$KM" "$RUN/km/synthetic_ok.ots" "$RUN/design_test.md" > /dev/null 2>&1; r2=$?
$PY -I -B "$MB/ops/freeze_c2.py" "$RUN/fz3" "$KM" "$RUN/km/synthetic_bad.ots" "$RUN/design_test.md" > /dev/null 2>&1; r3=$?
$PY -I -B "$MB/ops/freeze_c2.py" "$RUN/fz4" "$RUN/km/changed_kit.txt" "$RUN/km/changed_ok.ots" "$RUN/design_test.md" > /dev/null 2>&1; r4=$?
$PY -I -B "$MB/ops/freeze_c2.py" "$RUN/fz5" "$KM" "$RUN/km/marker.txt" "$RUN/design_test.md" > /dev/null 2>&1; r5=$?
check "freeze: TEST marker with --test is PASS ots=test, never the registered form" "[ $r1 = 0 ] && [ \"\$(head -1 $RUN/fz1/C2-FREEZE.txt)\" = 'PASS C2-FREEZE kit_manifest=$K8 ots=test design=$D8' ]"
check "freeze: synthetic header of the digest is PASS in REDACTED_NAME's form" "[ $r2 = 0 ] && head -1 $RUN/fz2/C2-FREEZE.txt | command grep -Eqx 'PASS C2-FREEZE kit_manifest=$K8 ots=ok design=$D8'"
check "freeze: a header of another digest is FAIL" "[ $r3 = 3 ] && head -1 $RUN/fz3/C2-FREEZE.txt | command grep -q '^FAIL C2-FREEZE .*ots=MISMATCH'"
check "freeze: a listed sha256 that differs from its file is FAIL" "[ $r4 = 3 ] && head -1 $RUN/fz4/C2-FREEZE.txt | command grep -q '^FAIL C2-FREEZE .*1 of 23 listed files missing or changed'"
check "freeze: the TEST marker without --test is FAIL" "[ $r5 = 3 ] && head -1 $RUN/fz5/C2-FREEZE.txt | command grep -q '^FAIL C2-FREEZE .*ots=MISMATCH'"
echo "fails $fails"
[ $fails = 0 ] && echo "E2E TEST PASS" || echo "E2E TEST FAIL"
exit $fails
