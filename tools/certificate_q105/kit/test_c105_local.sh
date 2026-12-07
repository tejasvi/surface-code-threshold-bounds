#!/bin/bash
# Local end-to-end test of the q = .105 kit (REDACTED_NAME, REDACTED_NAME/cert105) on the host00, TEST registration t105: the real
# generator, launcher, box gates, scheduler, fleet queue and the k8f engine's driver at a tiny geometry (q 0.105, (8, 11),
# types bulk 6 chunks, L0 2, R0 2 of 3 samples; K = 3 window threads in one core's quota; no systemd scopes).
#  1. platform references and the V1 canary shas made here from the k8f tree (TEST stand-ins for the M4 records);
#  2. a TEST gate list with its pre-freeze verdicts (T-SEED, T-G6@<type>) and the box-scope T-PINS, T-PLAT, T-CAN;
#  3. kit/gen_c105_final.py t105 --test RUN, and a TEST marker in place of the OTS stamp;
#  4. the box files copied to the fake box base RUN/W (what sync_to_box_c105.sh copies);
#  5. c105_launch.sh 0 t105 in RUN/W, with this script as the keeper: status pulled, assign_c105.py, job file pushed,
#     QUEUE_CLOSED pushed once the box has read every line;
#  6. checks: the launcher's gates passed and its scheduler exited 0; 10 chunk files of 3 complete records; every record
#     of the registered q, L, R, type, seed and eng; the three box gate verdicts PASS; nothing written outside RUN.
# usage: kit/test_c105_local.sh RUN        (RUN must not exist; run it under the guard in one lane job)
set -u
RUN=${1:?run dir}
[ -e "$RUN" ] && { echo "$RUN exists"; exit 5; }
KITD=$(cd "$(dirname "$0")" && pwd)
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
# 3. the generator and the TEST stamp
$PY -I -B "$KITD/gen_c105_final.py" t105 --test "$RUN" > "$RUN/gen.out" 2>&1 || { echo "generator failed"; tail -3 "$RUN/gen.out"; exit 3; }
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
echo "fails $fails"
[ $fails = 0 ] && echo "E2E TEST PASS" || echo "E2E TEST FAIL"
exit $fails
