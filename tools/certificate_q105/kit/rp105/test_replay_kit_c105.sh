#!/bin/bash
# test_replay_kit_c105.sh (REDACTED_NAME desk, written by successor REDACTED_NAME; REDACTED_NAME's word 2026-12-01): host00 test of kit R (the q = .105
# replay kit: kit/rp105/mk_replay_kit_c105.sh, box_rp105.sh, verdict_rp105_v1.py) with GATE_NOSCOPE=1, at small L
# (q 0.105, L 16, R 23, Rm 23, mband 24, REDACTED_NAME's smoke point) on TEST seeds 9798500101..103 (never certificate seeds).
# Chunk files are made by the snapshot's own s1drv.py from a checked scratch copy of code_c105 (code_c105 itself is never
# run). Steps (each prints PASS or FAIL; the last line is "REPLAY KIT TEST PASS n/n" or "REPLAY KIT TEST FAIL"):
#   1 make three test chunks (bulk c00000: bulk; L c00000: L0,L1,L2,bulk; R c00001: R0; 3 draws each) and their SUMS;
#   2 mk_replay_kit_c105.sh on a 4-line list (two draws of the L chunk) builds; a list line with a wrong sha256 is refused;
#   3 box_rp105.sh replay on the kit: exit 0, the job file in the run's form (cwd KIT/snap, s1drv/s1replay.py . 3 ... code_r2);
#   4 verdict_rp105_v1.py with replay box node04: REPLAYS PASS replays=4/4 (exit 0);
#   5 the same with replay box node01, a producer: REFUSED (exit 3);
#   6 a planted chunk (s 2's L1.nres + 1) in its own kit: box_rp105.sh exits non-zero, the verdict is DETERMINISM STOP (exit 1);
#   7 a run copy without one output: REPLAYS INCOMPLETE (exit 2);
#   8 a second run into a non-empty run dir is refused (exit 5).
# usage: test_replay_kit_c105.sh OUTDIR   (OUTDIR must not exist; PY = the main venv)
set -u
T=${1:?outdir}
[ ! -e "$T" ] || { echo "$T exists"; exit 2; }
MB=REDACTED_PATH/cert105
K=$MB/kit/rp105
PY=REDACTED_PATH/venv/bin/python
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 OPENBLAS_CORETYPE=REDACTED_BLAS_KERNEL
export S3P_MARG=ndr16 S3P_NO_MWPM=1 PYTHONDONTWRITEBYTECODE=1 GATE_NOSCOPE=1 RP_PY=$PY
mkdir -p "$T/res" "$T/q" || exit 3
T=$(cd "$T" && pwd -P)
np=0; nf=0
ok() { echo "step $1: PASS ${2:-}"; np=$((np + 1)); }
no() { echo "step $1: FAIL ${2:-}"; nf=$((nf + 1)); }
# 1
cp -r "$MB/code_c105" "$T/gen_snap" && (cd "$T/gen_snap" && sha256sum -c --quiet SHA256SUMS) || { echo "scratch snapshot copy failed"; exit 3; }
g1=0
(cd "$T/gen_snap" && $PY -I -B s1drv/s1drv.py . 3 0.105 16 23 23 24 bulk bulk 3 9798500101 "$T/res/c105_bulk_c00000.jsonl" - code_r2) > "$T/gen_bulk.log" 2>&1 || g1=1
(cd "$T/gen_snap" && $PY -I -B s1drv/s1drv.py . 3 0.105 16 23 23 24 L L0,L1,L2,bulk 3 9798500102 "$T/res/c105_L_c00000.jsonl" - code_r2) > "$T/gen_L.log" 2>&1 || g1=1
(cd "$T/gen_snap" && $PY -I -B s1drv/s1drv.py . 3 0.105 16 23 23 24 R R0 3 9798500103 "$T/res/c105_R_c00001.jsonl" - code_r2) > "$T/gen_R.log" 2>&1 || g1=1
(cd "$T/res" && sha256sum c105_*.jsonl > "$T/res.SHA256SUMS")
nl=$(cat "$T"/res/c105_*.jsonl 2>/dev/null | wc -l)
[ $g1 = 0 ] && [ "$nl" = 9 ] && ok 1 "(3 chunk files, 9 records)" || no 1 "(generation rc $g1, $nl records)"
sh() { awk -v n="$1" '$2 == n {print $1}' "$T/res.SHA256SUMS"; }
printf 'node01 REDACTED_ZONE 0 37 0 0\nnode02 REDACTED_ZONE 1 37 0 0\n' > "$T/boxes.txt"
printf '83 3 res_c105/c105_bulk_c00000.jsonl s1drv/s1drv.py\n109 3 res_c105/c105_L_c00000.jsonl s1drv/s1drv.py\n' > "$T/q/machine00.jobs"
printf '106 3 res_c105/c105_R_c00001.jsonl s1drv/s1drv.py\n' > "$T/q/machine01.jobs"
{ echo "rp_bulk_c00000_s1 c105_bulk_c00000.jsonl 1 bulk bad:bulk $(sh c105_bulk_c00000.jsonl)"
  echo "rp_L_c00000_s2 c105_L_c00000.jsonl 2 L bad:L2 $(sh c105_L_c00000.jsonl)"
  echo "rp_R_c00001_s0 c105_R_c00001.jsonl 0 R bad:R0 $(sh c105_R_c00001.jsonl)"
  echo "rp_L_c00000_s0 c105_L_c00000.jsonl 0 L spot:L $(sh c105_L_c00000.jsonl)"; } > "$T/list.txt"
# 2
bash "$K/mk_replay_kit_c105.sh" "$T/kit" "$T/list.txt" "$T/res" "$T/res.SHA256SUMS" > "$T/mk.out" 2>&1; r1=$?
awk 'NR == 1 {c = substr($6, 1, 1); $6 = (c == "0" ? "1" : "0") substr($6, 2)} {print}' "$T/list.txt" > "$T/list_badsha.txt"
bash "$K/mk_replay_kit_c105.sh" "$T/kit_badsha" "$T/list_badsha.txt" "$T/res" "$T/res.SHA256SUMS" > "$T/mk_badsha.out" 2>&1; r2=$?
[ $r1 = 0 ] && [ "$(ls "$T/kit/in" | wc -l)" = 3 ] && [ $r2 = 3 ] && [ ! -e "$T/kit_badsha.tar" ] && ok 2 "(kit built: $(cat "$T/mk.out" | cut -c1-160); wrong sha256 refused)" || no 2 "(mk rc $r1, bad-sha rc $r2)"
# 3
bash "$T/kit/rp105/box_rp105.sh" replay "$T/run1" > "$T/run1.out" 2>&1; r3=$?
form=$(awk -F'\t' -v k="$T/kit" -v py="$PY" '{split($1, a, "_"); s = substr(a[4], 2)
  want = py " -I -B s1drv/s1replay.py . 3 " k "/in/c105_" a[2] "_" a[3] ".jsonl " s " code_r2"
  if ($3 != k "/snap" || $4 != want || $2 != $1 ".out") bad++} END {print NR, bad + 0}' "$T/run1/jobs_replay.tsv")
[ $r3 = 0 ] && [ "$form" = "4 0" ] && ok 3 "(rc 0; 4 jobs in the run's form; $(awk '/MATCH, /' "$T"/run1/*.out | wc -l) summary lines)" || no 3 "(rc $r3, form '$form')"
# 4
$PY -I -B "$K/verdict_rp105_v1.py" "$T/kit/REPLAY_LIST.txt" "$T/run1" "$T/res" "$T/res.SHA256SUMS" "$T/q" "$T/boxes.txt" node04 > "$T/v1.out" 2>&1; r4=$?
[ $r4 = 0 ] && awk 'END {exit !($0 ~ /^REPLAYS PASS replays=4\/4 match=4 diff=0 bad=3 spot=1 box=node04 /)}' "$T/v1.out" && ok 4 "($(tail -1 "$T/v1.out" | cut -c1-120))" || no 4 "(rc $r4: $(tail -1 "$T/v1.out" | cut -c1-200))"
# 5
$PY -I -B "$K/verdict_rp105_v1.py" "$T/kit/REPLAY_LIST.txt" "$T/run1" "$T/res" "$T/res.SHA256SUMS" "$T/q" "$T/boxes.txt" node01 > "$T/v2.out" 2>&1; r5=$?
[ $r5 = 3 ] && awk 'END {exit !($0 ~ /^REFUSED: .*produced on node01, the replay box/)}' "$T/v2.out" && ok 5 "(producer box refused)" || no 5 "(rc $r5: $(tail -1 "$T/v2.out" | cut -c1-200))"
# 6
mkdir -p "$T/resp" && cp "$T/res/c105_bulk_c00000.jsonl" "$T/res/c105_R_c00001.jsonl" "$T/resp/" || exit 3
$PY -I -c 'import json, sys
out = []
for l in open(sys.argv[1]):
    r = json.loads(l)
    if r["s"] == 2:
        for e in r["per_target"]:
            if e["type"] == "L1": e["nres"] += 1
    out.append(json.dumps(r))
open(sys.argv[2], "w").write("\n".join(out) + "\n")' "$T/res/c105_L_c00000.jsonl" "$T/resp/c105_L_c00000.jsonl" || exit 3
(cd "$T/resp" && sha256sum c105_*.jsonl > "$T/resp.SHA256SUMS")
awk -v n="$(awk '$2 == "c105_L_c00000.jsonl" {print $1}' "$T/resp.SHA256SUMS")" '$2 == "c105_L_c00000.jsonl" {$6 = n} {print}' "$T/list.txt" > "$T/listp.txt"
bash "$K/mk_replay_kit_c105.sh" "$T/kitp" "$T/listp.txt" "$T/resp" "$T/resp.SHA256SUMS" > "$T/mkp.out" 2>&1; r6a=$?
bash "$T/kitp/rp105/box_rp105.sh" replay "$T/runp" > "$T/runp.out" 2>&1; r6b=$?
$PY -I -B "$K/verdict_rp105_v1.py" "$T/kitp/REPLAY_LIST.txt" "$T/runp" "$T/resp" "$T/resp.SHA256SUMS" "$T/q" "$T/boxes.txt" node04 > "$T/v3.out" 2>&1; r6c=$?
[ $r6a = 0 ] && [ $r6b != 0 ] && [ $r6c = 1 ] && awk 'END {exit !($0 ~ /^DETERMINISM STOP: rp_L_c00000_s2: s 2: DIFF L1\.nres: /)}' "$T/v3.out" && ok 6 "($(tail -1 "$T/v3.out" | cut -c1-140))" || no 6 "(mk $r6a, box $r6b, verdict $r6c: $(tail -1 "$T/v3.out" | cut -c1-200))"
# 7
rsync -a --exclude rp_R_c00001_s0.out "$T/run1/" "$T/run1_missing/" || exit 3
$PY -I -B "$K/verdict_rp105_v1.py" "$T/kit/REPLAY_LIST.txt" "$T/run1_missing" "$T/res" "$T/res.SHA256SUMS" "$T/q" "$T/boxes.txt" node04 > "$T/v4.out" 2>&1; r7=$?
[ $r7 = 2 ] && awk 'END {exit !($0 ~ /^REPLAYS INCOMPLETE: rp_R_c00001_s0: no output/)}' "$T/v4.out" && ok 7 "(missing output: INCOMPLETE)" || no 7 "(rc $r7: $(tail -1 "$T/v4.out" | cut -c1-200))"
# 8
bash "$T/kit/rp105/box_rp105.sh" replay "$T/run1" > "$T/run1_again.out" 2>&1; r8=$?
[ $r8 = 5 ] && ok 8 "(non-empty run dir refused)" || no 8 "(rc $r8)"
[ $nf = 0 ] && echo "REPLAY KIT TEST PASS $np/8" || echo "REPLAY KIT TEST FAIL ($nf failed, $np passed)"
[ $nf = 0 ]
