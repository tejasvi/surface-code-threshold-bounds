#!/bin/bash
# Local test of the q = .104 certificate kit (never a run): the margin study's kit/test_m103_local.sh steps for the
# certificate, first the pre-review part on REDACTED_NAME's synthetic Command 2'' output (REDACTED_NAME 18:43Z: "generate the kit, then a
# dry launcher run that refuses on a missing PASS file").  Main VM light rule: run every step through trun_c104.sh beside
# this script (one core, own scope, MemoryMax 16G, coreh_guard_v2 cap 0.15 core-h).
#   test_c104_local.sh STEP RUN [ARG...]     RUN = REDACTED_NAME/cert104/c104/test/run_<stamp> (made by step snap; nothing deleted)
# steps (in this order):
#   snap       KD/make_snapshot_c104.sh TREE KD/../src RUN/code_c104
#   canary     in RUN/code_c104: v1_replay_r 0.102 8/15 directly and through vrun_r2.py T -> RUN/canary/ (ee9768c2 and
#              c619cb73), platform_record_r2.py -> RUN/canary/platform_r2_main.json
#   g8         the g8 re-test on this kit (C-G8): the fixtures ok, F1, F2, F2b, F3 on copies of RUN/code_c104, 4 scheduler
#              runs each, no scopes; the kill case with REAL scopes; -> RUN/g8/g8_summary.tsv; then the C-G8 verdict
#   synfix CMD2_OUT   TEST fixtures for the synthetic design: the seed draw (kit/draw_seed_c104.py -> RUN/seed_record_SYN.json);
#              the TEST gate list RUN/gates_syn/launch_gates_SYN.json built BY PROGRAM from the template v7 Sec. 8 table (names
#              with {{L}} filled, scope and phase from its "where, when" column, the sources its rows) with pass regexes in
#              REDACTED_NAME's agreed forms at the Command 2'' design (L, R, mband, the drawn base, the chunk counts, the kit and
#              look shas; part 2's forms for C-V1, C-V2, C-V5r2, C-V6, C-V3, C-V4, C-G1, C-G2, C-G3); synthetic PASS files
#              for every pre-freeze run gate (evidence "TEST FIXTURE"), the real C-G8 verdict from step g8 (copied)
#   synthetic CMD2_OUT COST_PILOT COST_S2 TOKENS   RUN/code_c104/kit/make_c104_design.py --synthetic RUN CMD2_OUT
#              RUN/seed_record_SYN.json COST_PILOT COST_S2 TOKENS -> RUN/Wsyn/prereg_c104 (TEST-NOT-A-REGISTRATION at the
# [internal cost accounting omitted]
#   jobs       the job list of that FINAL (c104_q/make_c104_jobs.py): counts per type, seeds (seed_base + 10^6 i_t + chunk),
#              names, fields, the 20 box shares (union = list), every type reaching each of its look boundaries at the same
#              place of the launch order (within one round of the seven types)
#   ancert     the analysis program c104_q/an_cert_c104.py (REG Sec. 7; REDACTED_NAME B4.144 A1): on the synthetic FINAL with no
#              record (its own kmax and unions at the registered sizes: INCOMPLETE, rc 6), refusing a changed c_j, an eps*
#              or a seed step other than the REG's (rc 3); then on a small TEST design (the --test sizes) with fixture
#              records on two box dirs: the look program (twice), the merge, and the analysis with --sums and --kit-log, in
#              the cases all accepted at look 1 (a bad sample after the accepting look not counted), bulk continue then
#              accept at look 2, a stall line accepted at look 3, futility F1 in L0 (rc 4, the kit stopped), bulk
#              incomplete (rc 6); a changed kit log (rc 5), a record with a wrong seed, a file changed after the SUMS list
#              and a file missing from it (rc 3 each); copies that differ in a record field (the merge's determinism STOP)
#   looktest CMD2_OUT   C-LOOKTEST's harness on the synthetic design: RUN/code_c104/kit/test_look_c104.py SNAP CMD2_OUT
#              RUN/looktest (the look program at those sizes on fake records, checked against the built decisions and the
#              analysis program) and the C-LOOKTEST verdict on its summary into RUN/gates_looktest
#   dryneg     the dry launcher: the registered box files copied to their box paths under RUN/Wsyn; check_gates_v2 --phase all
#              --box on the package (the launcher's own gate check) with the box gates written by box_gates_c104.py: GATES
#              OK; then consistent re-registrations without the C-V6@<L> PASS file and with a FAIL C-G1 line, each launched
#              (c104_launch.sh 0 20 c104): both refused before any chunk (no job list, no scheduler); the template diff
#              of the gate list by program
#   blind      a scan of the snapshot's runner c104_q/ for the words flag / long / reach outside the look program and the
#              analysis program (REG Sec. 7: it reads the records after the run)
#   gatesA / gatesB / gatesC   the gate session's roles on the host00: a TEST gate kit RUN/gate/kit16
#              (gatekit/mk_gate_kit_c104.sh: q .104, L 16, GATE_S0 9,798,600,000, small MemoryMax, role C's V3 / V4 at
#              (8, 11) with 2 runs per Rm and n 1, its stall gate at (8, 11) with cap 60 s and 1 sample, the driver gate at
#              (16, 23), 4 at a time), drive_gc104.sh with psched_ff's PSCHED_NOSCOPE=1 and the tree's GATE_NOSCOPE=1 ->
#              RUN/gate/run<ROLE>
#   gatesv     the TEST gate list RUN/gates/launch_gates_TEST.json, built BY PROGRAM from the template's Sec. 8 table at L 16
#              with every agreed form (TEST values), and the TEST verdicts into RUN/gates by kit/verdict_c104.py: C-G6@16,
#              C-V1K3@16, C-V1F@16, C-V6@16 from roles A and B, C-V3, C-V4, C-G1, C-G2, C-G3 from role C (C-G8 from step
#              g8), C-SEED from a TEST audit (and a clash audit: FAIL), C-FREEZE from TEST manifests with proof-shaped
#              stamps (and a mismatched one: FAIL); fixture lines in the agreed forms for C-V1, C-V2, C-V5r2, C-V6 (run on
#              the frozen snapshot by kit/vsuite_c104.sh), C-KITTEST and C-LOOKTEST; every verdict file against the list
#   design     RUN/code_c104/kit/make_c104_design.py --test RUN -> RUN/W/prereg_c104 (L 16, chunk 4); simulated sync
#   launch     RUN/W/c104_q/c104_launch.sh 0 1 c104 (no scopes; every launch gate, the box gates of this VM) with a keeper's
#              look loop beside it (c104_q/look_c104.py on res_c104 every 4 s, its decision files pushed to
#              res_c104/looks/) until the scheduler ends (0: every type accepted, 6: FUTILE); then the merge and the
#              analysis program with --sums and --kit-log: every kit decision reproduced
#   neg        refusals: DESIGN_SHA256, res_c104/ of another registration, a box file, an unknown phase, a KIT_FAULT file,
#              consistent re-registrations whose package holds a FAIL verdict (C-V6@16) or lacks one (C-G8) or a list that
#              differs from its source file; the box gates on a changed tree file, platform record and canary; the
#              generator with a FAIL verdict, again, and outside the snapshot; make_c104_jobs with a seed step under the
#              chunks
#   regages    the generator's check of a filled REG's fail-safe ages (make_c104_design.py --check-reg-ages; REDACTED_NAME B4.152
#              n1): REDACTED_NAME's test fill reg104/test_fill_3/REG_q104_v1.md (1 h, 4 h 30 min, 30 min: match, rc 0) and a copy with
#              the box age changed to 2 h (refused, rc 8)
#   summary    RUN/KITTEST_SUMMARY.tsv for C-KITTEST: "#snapshot<TAB>sha256=<the snapshot's SHA256SUMS>", then one row per
#              step above, "step<TAB>rc<TAB>ok|FAIL" (rc from its guard log, ok from the step's own success lines)
set -u
STEP=$1; RUN=$2; shift 2
KD=$(cd "$(dirname "$0")" && pwd)
MB=REDACTED_PATH/cert104/c104
TREE=REDACTED_PATH/r2m_tree_q103/code_q103mpk2_20261106
TPL=REDACTED_PATH/reg104/REG_q104_TEMPLATE_v7.md
PY=REDACTED_PATH/venv/bin/python
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 OPENBLAS_CORETYPE=REDACTED_BLAS_KERNEL
export S3P_MARG=ndr16 S3P_NO_MWPM=1 PYTHONDONTWRITEBYTECODE=1 SCHED2_NOSCOPE=1 SCHED_PY=$PY
C=$RUN/code_c104; T=$RUN/W; TS=$RUN/Wsyn
FS=$TS/prereg_c104/pw_s3_c104_FINAL.json
FINAL=$T/prereg_c104/pw_s3_c104_FINAL.json
PYB="$PY -I -B"
BOXN=$(curl -s -m 10 -H 'Metadata-Flavor: REDACTED_VENDOR' REDACTED_METADATA_URL)
sim_sync() {   # copy every registered box file (src != dst) to its box path under the test dir
  $PYB - "$1" <<'EOF' | while read -r s d; do [ -e "$d" ] && cmp -s "$s" "$d" && continue; mkdir -p "$(dirname "$d")"; cp "$s" "$d" || exit 3; done
import json, sys
for k, (s, d) in json.load(open(sys.argv[1]))["box_files"].items():
    if s != d:
        print(s, d)
EOF
}
case "$STEP" in
  snap)
    mkdir -p "$(dirname $RUN)"; [ -e $RUN ] && { echo "$RUN exists"; exit 5; }
    mkdir $RUN && bash $KD/make_snapshot_c104.sh $TREE $KD/../src $C ;;
  canary)
    mkdir -p $RUN/canary || exit 3
    (cd $C && $PYB v1_replay_r.py 0.102 8 15 15 16 60 777) > $RUN/canary/v1r_main.txt || exit 3
    (cd $C && $PYB vrun_r2.py T v1_replay_r.py 0.102 8 15 15 16 60 777) > $RUN/canary/v1r2_main.txt || exit 3
    (cd $C && $PYB platform_record_r2.py $RUN/canary/platform_r2_main.json) || exit 3
    sha256sum $RUN/canary/v1r*_main.txt
    [ "$(sha256sum < $RUN/canary/v1r_main.txt | cut -c1-64)" = ee9768c21de8725110bdd574c687069dfa366a104b383cb9a8b1d6467262814c ] && echo "v1r_main.txt PASS" || echo "v1r_main.txt FAIL"
    [ "$(sha256sum < $RUN/canary/v1r2_main.txt | cut -c1-64)" = c619cb7308d4f81294aed561485708b668dd6b09111370c90811f19db5925765 ] && echo "v1r2_main.txt PASS" || echo "v1r2_main.txt FAIL" ;;
  g8)
    G8=$RUN/g8; [ -e $G8 ] && { echo "$G8 exists"; exit 5; }
    mkdir -p $G8 || exit 3
    printf '#snapshot\tsha256=%s\n' "$(sha256sum < $C/SHA256SUMS | cut -c1-64)" > $G8/g8_summary.tsv
    for c in ok F1 F2 F2b F3; do
      G=$G8/$c
      cp -r $C $G && [ -z "$(find $G -type l)" ] && chmod -R u+w $G || exit 3
      case $c in
        F1) $PYB - "$G/nd_kw_cskew3r.py" <<'EOF' || exit 3
import sys
p = sys.argv[1]; s = open(p).read(); a = "def nd_marginals_resid(kw, te, leafcells=16):\n    plan = _plan(kw, leafcells)\n"
assert s.count(a) == 1
open(p, "w").write(s.replace(a, a + "    _pm1_int8(plan[\"sig\"] * 0.5)                # REDACTED_NAME g8 F1 fixture: the int8 sign assert, reached from a K = 3 worker\n"))
EOF
        ;;
        F2) $PYB - "$G/r2mem.py" "$G/r2thr.py" <<'EOF' || exit 3
import sys
p, q = sys.argv[1], sys.argv[2]
open(p, "a").write("\n\ndef g8_touch(P):                                      # REDACTED_NAME g8 F2 fixture (copies only)\n"
                   "    v = next(x for d in list(P.spec.values()) + list(P.windows.values()) for x in d.values()\n"
                   "             if isinstance(x, np.ndarray) and not x.flags.writeable)\n"
                   "    v[(0,) * v.ndim] = v[(0,) * v.ndim]\n")
s = open(q).read(); a = "        a, b = ab\n        kw = s[\"kw\"]\n"
assert s.count(a) == 1
open(q, "w").write(s.replace(a, a + "        import r2mem; r2mem.g8_touch(self)                # REDACTED_NAME g8 F2 fixture: a read-only write in an r2mem call from a worker\n"))
EOF
        ;;
        F2b) $PYB - "$G/r2thr.py" <<'EOF' || exit 3
import sys
q = sys.argv[1]; s = open(q).read(); a = "        a, b = ab\n        kw = s[\"kw\"]\n"
inj = ("        _ro = next(v for d in list(self.spec.values()) + list(self.windows.values()) for v in d.values()\n"
       "                   if isinstance(v, np.ndarray) and not v.flags.writeable)   # REDACTED_NAME g8 F2b fixture\n"
       "        _ro[(0,) * _ro.ndim] = _ro[(0,) * _ro.ndim]\n")
assert s.count(a) == 1; open(q, "w").write(s.replace(a, a + inj))
EOF
        ;;
        F3) $PYB - "$G/r2thr.py" <<'EOF' || exit 3
import sys
q = sys.argv[1]; s = open(q).read(); a = "        a, b = ab\n        kw = s[\"kw\"]\n"
assert s.count(a) == 1
open(q, "w").write(s.replace(a, a + "        raise RuntimeError(\"synthetic non-r2m failure in a worker\")   # REDACTED_NAME g8 F3 fixture\n"))
EOF
        ;;
      esac
      echo "4 4 res_c104/c104_bulk_c00000.jsonl thr_driver.py . 3 0.104 32 47 47 48 4 9798032700 res_c104/c104_bulk_c00000.jsonl - bulk 0 code_r2" > $G/jobs.txt
      rcs=""
      for k in 1 2 3 4; do (cd $G && $PYB c104_q/sched_c104.py jobs.txt 1 100 qec-REDACTED_NAME-c104g 1 600 300 60 > sched$k.log 2>&1); rcs="$rcs $?"; done
      O=$G/res_c104/c104_bulk_c00000.jsonl; A=$G/res_c104/attempts/c104_bulk_c00000.jsonl.txt
      nl=$(cat $O 2>/dev/null | wc -l); ns=$(awk '/"stalled": true/' $O 2>/dev/null | wc -l)
      kr=$(awk '/kit_fault=/' $A 2>/dev/null | wc -l); kf=$(ls $G/res_c104 2>/dev/null | awk '/^KIT_FAULT_/' | wc -l)
      sl=$([ -e $G/res_c104/STALL_LIMIT ] && echo yes || echo no)
      printf '%s\texits=%s\tlines=%s\tstall=%s\tkf_rows=%s\tkf_files=%s\tstall_limit=%s\n' $c "${rcs# }" $nl $ns $kr $kf $sl >> $G8/g8_summary.tsv
      echo "g8 $c: exits$rcs; lines $nl (stall $ns); STALL_LIMIT $sl; KIT_FAULT $(cat $G/res_c104/KIT_FAULT_* 2>/dev/null | head -1 | cut -c1-120)"
    done
    K=$G8/kill; mkdir -p $K/c104_q && cp $C/c104_q/sched_c104.py $K/c104_q/ || exit 3
    cat > $K/thr_driver.py <<'EOF'
import sys, os, json, time, signal
a = sys.argv[3:]                             # thr_driver.py TREE K, then cert_driver's arguments
q, L, R, ns, seed, out, btype = float(a[0]), int(a[1]), int(a[2]), int(a[5]), int(a[6]), a[7], a[9]


def term(sig, frame):                        # a stopped attempt that prints an r2m-looking traceback: never a kit fault
    print('Traceback (most recent call last):\n  File "/x/code_c104/r2mem.py", line 70, in share_arrays\n'
          'ValueError: assignment destination is read-only', flush=True)
    sys.exit(1)


signal.signal(signal.SIGTERM, term)
act = json.load(open("fake_schedule.json"))[str(seed)]
n = open(out, "rb").read().count(b"\n") if os.path.exists(out) else 0
for s in range(n, ns):
    x = act[min(s, len(act) - 1)]
    if x == "hang":
        time.sleep(3600)
    time.sleep(x)
    with open(out, "a") as f:
        f.write(json.dumps({"q": q, "L": L, "R": R, "type": btype, "seed": seed, "s": s, "eng": "fake", "t_pw": x}) + "\n")
EOF
    echo '{"9798096101": [0.2, "hang", 0.2], "9798096102": [0.8, 0.8, 0.8, 0.8]}' > $K/fake_schedule.json
    cd $K || exit 2
    echo "1 3 res_c104/c104_bulk_c00001.jsonl thr_driver.py . 3 0.104 96 143 143 144 3 9798096101 res_c104/c104_bulk_c00001.jsonl - bulk 0 code_r2" > jobsk1.txt
    env -u SCHED2_NOSCOPE $PYB c104_q/sched_c104.py jobsk1.txt 2 4 qec-REDACTED_NAME-c104k 1 3600 3 2 > runk1.out 2>&1; echo "kill run 1 (scopes; sample limit 3 s, rerun 2 s) rc=$?: $(tail -1 runk1.out)"
    echo "1 4 res_c104/c104_bulk_c00002.jsonl thr_driver.py . 3 0.104 96 143 143 144 4 9798096102 res_c104/c104_bulk_c00002.jsonl - bulk 0 code_r2" > jobsk2.txt
    env -u SCHED2_NOSCOPE $PYB c104_q/sched_c104.py jobsk2.txt 2 4 qec-REDACTED_NAME-c104k 1 2 3 2 > runk2.out 2>&1; echo "kill run 2 (scopes; job cap 2 s) rc=$?: $(tail -1 runk2.out)"
    A1=res_c104/attempts/c104_bulk_c00001.jsonl.txt; A2=res_c104/attempts/c104_bulk_c00002.jsonl.txt
    ul=$(systemctl list-units --all --no-legend 'qec-REDACTED_NAME-c104k-*' | wc -l)
    swd=$(cat $A1 $A2 | awk '/sample_watchdog=/' | wc -l); rwd=$(cat $A1 $A2 | awk '/rerun_watchdog=/' | wc -l)
    jwd=$(cat $A1 $A2 | awk '$NF == "watchdog"' | wc -l); kr=$(cat $A1 $A2 | awk '/kit_fault=/' | wc -l)
    nst=$(cat res_c104/c104_bulk_*.jsonl | awk '/"stalled": true/' | wc -l)
    echo "units left loaded: $ul; sample-watchdog rows $swd, rerun-watchdog rows $rwd, job-watchdog rows $jwd, kit_fault rows $kr, stall lines $nst"
    printf 'kill\tsample_wd=%s\trerun_wd=%s\tjob_wd=%s\tstall=%s\tstall_want=1\tkf_rows=%s\tunits_left=%s\n' $swd $rwd $jwd $nst $kr $ul >> $G8/g8_summary.tsv
    cat $G8/g8_summary.tsv
    $PYB $C/kit/verdict_c104.py C-G8 $RUN/gates $G8 $C/SHA256SUMS; echo "  C-G8 rc=$?" ;;
  synfix)
    CMD2=${1:?CMD2_OUT}
    [ -e $RUN/seed_record_SYN.json ] && { echo "seed record exists"; exit 5; }
    $PYB $C/kit/draw_seed_c104.py $RUN/seed_record_SYN.json || exit 3
    $PYB - $TPL $CMD2 $RUN/seed_record_SYN.json $RUN/gates_syn $C <<'EOF' || exit 3
import sys, re, json, os, hashlib
tpl, cmd2, srec, gd, snap = sys.argv[1:6]
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
sel = [l.strip() for l in open(cmd2) if l.strip().startswith("selected:")][0]
m = re.search(r"selected: L (\d+), bulk n \d+ \(n_max (\d+), looks \[([\d, ]+)\], c \[([\d, ]+)\]\), edge n \d+ \(n_max (\d+), "
              r"looks \[([\d, ]+)\], c \[([\d, ]+)\]\)", sel)
L, nmb, nme = int(m[1]), int(m[2]), int(m[5])
R = 3 * L // 2 - 1
lk = lambda a, c: ",".join(x.strip() for x in a.split(",")) + ":" + ",".join(x.strip() for x in c.split(","))
base = json.load(open(srec))["seed_base"]
kit8, look8 = sha(f"{snap}/SHA256SUMS")[:8], sha(f"{snap}/c104_q/look_c104.py")[:8]
P = re.escape(f"q=0.104 L={L} R={R} Rm={R} mband={R + 1} eng=code_r2")
form = {"C-FREEZE": r"^PASS C-FREEZE reg=([0-9a-f]{64}) reg_ots=\1 kit=([0-9a-f]{64}) kit_ots=\2$",
        "C-SEED": f"^PASS C-SEED q=0\\.104 base={base} types=7 bulk_chunks={nmb // 40} edge_chunks={nme // 40} overlaps=0$",
        "C-KITTEST": f"^PASS C-KITTEST kit={kit8} steps=(\\d+)/\\1$",
        "C-LOOKTEST": f"^PASS C-LOOKTEST look={look8} bulk={re.escape(lk(m[3], m[4]))} edge={re.escape(lk(m[6], m[7]))} cases=(\\d+)/\\1$",
        f"C-G6@{L}": f"^PASS C-G6@{L} {P} K=3 types=7 samples=21 memorymax=\\d+(,\\d+){{6}}$",
        f"C-V1K3@{L}": f"^PASS C-V1K3@{L} {P} K=3 lines=21 boxes=2 hash=([0-9a-f]{{16}}) single=\\1$",
        f"C-V1F@{L}": f"^PASS C-V1F@{L} {P} lines=21 tree=([0-9a-f]{{16}}) base=\\1$",
        f"C-V6@{L}": f"^PASS C-V6@{L} {P} samples=21 mismatches=0$",
        "C-G8": r"^PASS C-G8 kit=[0-9a-f]{8} stop=ok kill=ok$",
        "C-PINS": r"^PASS C-PINS box=[A-Za-z0-9-]+ tree=REDACTED_SHA freeze=REDACTED_SHA build=REDACTED_SHA$",
        "C-PLAT": r"^PASS C-PLAT box=[A-Za-z0-9-]+ platform=([0-9a-f]{8}) kit=\1 r2=([0-9a-f]{8}) kit_r2=\2$",
        "C-CAN": r"^PASS C-CAN box=[A-Za-z0-9-]+ canary=v1_replay_r q=0\.102 L=8 R=15 n=60 seed=777 v1r=ee9768c2 v1r2=c619cb73$",
        "C-V1": f"^PASS C-V1 q=0\\.104 kit={kit8} geoms=8:11,16:23,24:35 eng=code_r2 types=7 identical=21/21 outs=[0-9a-f]{{16}}$",
        "C-V2": f"^PASS C-V2 q=0\\.104 kit={kit8} geoms=8:11,16:23,24:35 eng=code_r2 trials=30 seed=2102 mismatching=0 outs=[0-9a-f]{{16}}$",
        "C-V5r2": f"^PASS C-V5r2 q=0\\.104 kit={kit8} eng=code_r2 windows=6 worst=\\S+ tol=1e-10 outs=[0-9a-f]{{16}}$",
        "C-V6": f"^PASS C-V6 q=0\\.104 kit={kit8} geoms=8:11,16:23,24:35 eng=code_r2 types=7 decodes=6300 seed=6102 mismatches=0 outs=[0-9a-f]{{16}}$",
        "C-V3": r"^PASS C-V3 q=0\.104 L=24 R=35 mband=36 eng=code_r2 runs=30 rm=35,23 seeds=3110-3124,3130-3144 event_mismatches=0 window_mismatches=0 windows=270$",
        "C-V4": r"^PASS C-V4 q=0\.104 L=24 R=35 Rm=35 mband=36 eng=code_r2 blocks=8x8 samples=10 seeds=4102,4104 block_event_mismatches=0 block_events=160 invalid=0$",
        "C-G1": f"^PASS C-G1 {P} equivalence=21/21$",
        "C-G2": f"^PASS C-G2 {P} resume=2/2$",
        "C-G3": r"^PASS C-G3 q=0\.102 L=24 R=35 Rm=35 mband=36 seed=9412404 cap=600 n=5 code_r2_allowed=yes$"}
t = open(tpl).read()
sec8 = t[t.index("## 8. FINAL JSON and launch gates"):t.index("## 9.")]
rows = re.findall(r"^\| (C-[A-Za-z0-9@{}]+) \| ([^|]+) \| ([^|]+) \|$", sec8, re.M)
assert len(rows) == 21, len(rows)
gl, fixtures = [], {}
for name0, where, what in rows:
    name = name0.replace("{{L}}", str(L))
    box = where.strip().startswith("box")
    rx = form.get(name, f"^PASS {re.escape(name)} TEST-FIXTURE$")
    gl.append({"name": name, "aliases": {f"C-V1F@{L}": ["C-V1-final"], "C-G8": ["C-g8"]}.get(name, []),
               "file": f"gates_box/{{box}}/{name}.txt" if box else f"gates/{name}.txt", "phase": "pre",
               "scope": "box" if box else "run", "line": "first", "pass": rx,
               "source": f"{os.path.basename(tpl)} Sec. 8 (TEST list): {name}: | {name0} | {where.strip()} | {what.strip()[:120]} |"})
    if not box and name != "C-G8":
        line = {"C-FREEZE": f"PASS C-FREEZE reg={'a' * 64} reg_ots={'a' * 64} kit={'b' * 64} kit_ots={'b' * 64}",
                "C-SEED": f"PASS C-SEED q=0.104 base={base} types=7 bulk_chunks={nmb // 40} edge_chunks={nme // 40} overlaps=0",
                "C-KITTEST": f"PASS C-KITTEST kit={kit8} steps=30/30",
                "C-LOOKTEST": f"PASS C-LOOKTEST look={look8} bulk={lk(m[3], m[4])} edge={lk(m[6], m[7])} cases=12/12",
                f"C-G6@{L}": f"PASS C-G6@{L} q=0.104 L={L} R={R} Rm={R} mband={R + 1} eng=code_r2 K=3 types=7 samples=21 memorymax=39,38,49,46,38,49,45",
                f"C-V1K3@{L}": f"PASS C-V1K3@{L} q=0.104 L={L} R={R} Rm={R} mband={R + 1} eng=code_r2 K=3 lines=21 boxes=2 hash={'c' * 16} single={'c' * 16}",
                f"C-V1F@{L}": f"PASS C-V1F@{L} q=0.104 L={L} R={R} Rm={R} mband={R + 1} eng=code_r2 lines=21 tree={'d' * 16} base={'d' * 16}",
                f"C-V6@{L}": f"PASS C-V6@{L} q=0.104 L={L} R={R} Rm={R} mband={R + 1} eng=code_r2 samples=21 mismatches=0",
                "C-V1": f"PASS C-V1 q=0.104 kit={kit8} geoms=8:11,16:23,24:35 eng=code_r2 types=7 identical=21/21 outs={'e' * 16}",
                "C-V2": f"PASS C-V2 q=0.104 kit={kit8} geoms=8:11,16:23,24:35 eng=code_r2 trials=30 seed=2102 mismatching=0 outs={'e' * 16}",
                "C-V5r2": f"PASS C-V5r2 q=0.104 kit={kit8} eng=code_r2 windows=6 worst=1e-13 tol=1e-10 outs={'e' * 16}",
                "C-V6": f"PASS C-V6 q=0.104 kit={kit8} geoms=8:11,16:23,24:35 eng=code_r2 types=7 decodes=6300 seed=6102 mismatches=0 outs={'e' * 16}",
                "C-V3": "PASS C-V3 q=0.104 L=24 R=35 mband=36 eng=code_r2 runs=30 rm=35,23 seeds=3110-3124,3130-3144 event_mismatches=0 window_mismatches=0 windows=270",
                "C-V4": "PASS C-V4 q=0.104 L=24 R=35 Rm=35 mband=36 eng=code_r2 blocks=8x8 samples=10 seeds=4102,4104 block_event_mismatches=0 block_events=160 invalid=0",
                "C-G1": f"PASS C-G1 q=0.104 L={L} R={R} Rm={R} mband={R + 1} eng=code_r2 equivalence=21/21",
                "C-G2": f"PASS C-G2 q=0.104 L={L} R={R} Rm={R} mband={R + 1} eng=code_r2 resume=2/2",
                "C-G3": "PASS C-G3 q=0.102 L=24 R=35 Rm=35 mband=36 seed=9412404 cap=600 n=5 code_r2_allowed=yes"}.get(name, f"PASS {name} TEST-FIXTURE")
        assert re.fullmatch(rx, line), (name, line, rx)
        fixtures[name] = line
os.makedirs(gd, exist_ok=True)
json.dump(gl, open(os.path.join(gd, "launch_gates_SYN.json"), "x"), indent=1)
for name, line in fixtures.items():
    open(os.path.join(gd, name + ".txt"), "x").write(line + "\n")
    open(os.path.join(gd, name + ".evidence.txt"), "x").write(f"# TEST FIXTURE: synthetic line for the pre-review dry test; no gate ran: {line}\n")
print(f"TEST list {len(gl)} gates (box {sum(1 for g in gl if g['scope'] == 'box')}); fixtures {len(fixtures)}; "
      f"placeholder forms: {sorted(g['name'] for g in gl if g['pass'].endswith('TEST-FIXTURE$'))}")
EOF
    cp $RUN/gates/C-G8.txt $RUN/gates/C-G8.evidence.txt $RUN/gates_syn/ || exit 3
    ls $RUN/gates_syn | wc -l ;;
  synthetic)
    CMD2=${1:?CMD2_OUT}; CP=${2:?COST_PILOT}; CS=${3:?COST_S2}; TK=${4:?TOKENS}
    mkdir -p $TS || exit 3
    $PYB $C/kit/make_c104_design.py --synthetic $RUN $CMD2 $RUN/seed_record_SYN.json $CP $CS $TK || exit 3
    sim_sync $FS || exit 3
    jq -c '[internal cost accounting omitted]' $FS
    jq -c '[internal cost accounting omitted]' $FS
    jq -c '.looks.bulk, .looks.L0' $FS
    echo "FINAL JSON bytes $(wc -c < $FS), box files $(jq '.box_files | length' $FS), launch gates $(jq '.launch_gates | length' $FS)" ;;
  jobs)
    $PYB $C/c104_q/make_c104_jobs.py $FS $RUN/jobs_all.txt || exit 3
    for b in $(seq 0 19); do $PYB $C/c104_q/make_c104_jobs.py $FS /dev/null 20 $b $RUN/jobs_box$b.txt > /dev/null || exit 3; done
    cat $RUN/jobs_box*.txt | sort > $RUN/jobs_union.txt
    echo "$(wc -l < $RUN/jobs_all.txt) jobs; box shares $(wc -l $RUN/jobs_box*.txt | awk '$2 != "total" {print $1}' | sort -n | uniq -c | tr '\n' ' '); union = list: $(sort $RUN/jobs_all.txt | cmp -s - $RUN/jobs_union.txt && echo yes || echo NO)"
    $PYB - $FS $RUN/jobs_all.txt <<'EOF'
import sys, re, json
d = json.load(open(sys.argv[1]))
T, base, st, L, R = d["types"], d["seed_base"], d["seed_step_type"], d["L"], d["R"]
bad, cnt, pos, seen = 0, {t: 0 for t in T}, {}, set()
for j, l in enumerate(open(sys.argv[2])):
    f = l.split()
    m = re.fullmatch(r"res_c104/c104_([A-Za-z0-9]+)_c(\d{5})\.jsonl", f[2])
    t, c = m.group(1), int(m.group(2))
    cnt[t] += 1
    seed = int(f[12]); seen.add(seed)
    bad += seed != base + st * T.index(t) + c or f[2] != f[13] or f[1] != "40" or f[11] != "40" or f[14] != "-" or f[15] != t
    bad += f[3:11] != ["thr_driver.py", ".", "3", "0.104", str(L), str(R), str(R), str(R + 1)] or f[0] != str(d["memory_max_gb"][t])
    for x in d["looks"][t]:
        if c == x["chunks"] - 1:
            pos[(t, x["j"])] = j
print("job lines (seeds, names, fields, MemoryMax):", "PASS" if bad == 0 else f"FAIL ({bad})", "; distinct seeds", len(seen))
print("chunks per type:", cnt, "(n_max/40:", {t: d["n_max"][t] // 40 for t in T}, ")")
for j in (1, 2, 3):
    ps = [pos[(t, j)] for t in T]
    print(f"look {j}: last chunk of each type at list positions {min(ps)}..{max(ps)} (spread {max(ps) - min(ps)}; one round = 7)")
EOF
    ;;
  ancert)
    N=$RUN/ancert; [ -e $N ] && { echo "$N exists"; exit 5; }
    mkdir -p $N || exit 3
    $PYB - $FS $C $N <<'EOF'
import sys, os, json, subprocess, hashlib, shutil
FINAL, SNAP, N = sys.argv[1:4]
AN, LOOK, MERGE = f"{SNAP}/c104_q/an_cert_c104.py", f"{SNAP}/c104_q/look_c104.py", f"{SNAP}/c104_q/merge_c104.py"
res = []


def run(args):
    p = subprocess.run([sys.executable, "-I", "-B"] + args, capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def check(name, ok, detail=""):
    res.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else f"  [{detail[-400:]}]"))


# 1. the registered design (the synthetic FINAL): the analysis program's own kmax and unions at the registered sizes
E = f"{N}/empty"
os.makedirs(E)
d = json.load(open(FINAL))
rc, out = run([AN, FINAL, E])
check("design: the synthetic FINAL, no record: own kmax = c_j, 7 unions <= 1e-9, INCOMPLETE (rc 6)",
      rc == 6 and "VERIFICATION FAILURE" not in out and out.count("(<= alpha_type 1e-09: yes)") == 7
      and "CERTIFICATE INCOMPLETE: undecided bulk L0 L1 L2 R0 R1 R2" in out, out)


def variant(name, mut):
    x = json.loads(json.dumps(d))
    mut(x)
    p = f"{N}/{name}.json"
    json.dump(x, open(p, "w"))
    return p


rc, out = run([AN, variant("cj_changed", lambda x: x["looks"]["bulk"][1].update(c=x["looks"]["bulk"][1]["c"] + 1)), E])
check("design: a changed c_j refused (rc 3)", rc == 3 and "VERIFICATION FAILURE (design self-check)" in out and "c_j" in out, out)
rc, out = run([AN, variant("eps_changed", lambda x: x["eps_star"].update(L1=1e-3)), E])
check("design: an eps* other than the REG's refused (rc 3)", rc == 3 and "eps_star, alpha_type or alpha_look differ" in out, out)
rc, out = run([AN, variant("step_changed", lambda x: x.update(seed_step_type=10000)), E])
check("design: a seed step other than 10^6 refused (rc 3)", rc == 3 and "seed step per type 10000" in out, out)

# 2. a small TEST design (the --test sizes) with fixture records: look program, merge, analysis
T = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
L, R = d["L"], d["R"]
row = lambda t: ([4, 6, 8], [0, 1, 2]) if t == "bulk" else ([2, 3, 4], [0, 0, 1])
td = {"name": "TEST-ANCERT-NOT-A-REGISTRATION", "q": 0.104, "L": L, "R": R, "Rm": R, "mband": R + 1, "types": T, "chunk": 4,
      "n_max": {t: 4 * row(t)[0][2] for t in T},
      "looks": {t: [{"j": j + 1, "n": 4 * row(t)[0][j], "chunks": row(t)[0][j], "c": row(t)[1][j]} for j in range(3)] for t in T},
      "eps_star": d["eps_star"], "alpha_type": d["alpha_type"], "alpha_look": d["alpha_look"], "seed_base": 9798700000,
      "seed_step_type": 10000, "test_thresholds": True}
TD = f"{N}/design_TEST.json"
json.dump(td, open(TD, "w"))


def rec(t, c, s, bad, stalled):
    seed = td["seed_base"] + td["seed_step_type"] * T.index(t) + c
    if stalled:
        return {"q": 0.104, "L": L, "R": R, "type": t, "seed": seed, "s": s, "stalled": True, "flag": True}
    return {"q": 0.104, "L": L, "R": R, "Rm": R, "mband": R + 1, "type": t, "seed": seed, "s": s, "eng": "code_r2",
            "flag": bad, "long": False, "nres": 0, "t_pw": 1.0, "maxrss_mb": 100}


def case(name, nch, bads=(), stalls=()):
    """chunk c of each type on box c mod 2, an interrupted copy (2 lines, other timings) of every third chunk on the
    other box; then the look program twice, the merge, the analysis with --sums and --kit-log"""
    base = f"{N}/{name}"
    for t in T:
        for c in range(nch.get(t, 0)):
            lines = [json.dumps(rec(t, c, s, (t, c, s) in bads, (t, c, s) in stalls)) for s in range(4)]
            for b, ls in ((c % 2, lines), ((c + 1) % 2, [json.dumps(dict(json.loads(x), t_pw=2.0)) for x in lines[:2]] if c % 3 == 0 else None)):
                if ls is not None:
                    os.makedirs(f"{base}/box{b}", exist_ok=True)
                    open(f"{base}/box{b}/c104_{t}_c{c:05d}.jsonl", "w").write("\n".join(ls) + "\n")
    for _ in range(2):
        rl, ol = run([LOOK, TD, base, f"{base}/looks"])
    rm, om = run([MERGE, f"{base}/merged", f"{base}/machine00", f"{base}/machine01"])
    ra, oa = run([AN, TD, f"{base}/merged", "--sums", f"{base}/merged.SHA256SUMS", "--kit-log", f"{base}/looks/decisions.log"])
    dec = " ".join(l.split(None, 1)[1] for l in open(f"{base}/looks/decisions.log")) if os.path.exists(f"{base}/looks/decisions.log") else ""
    return rl, rm, ra, oa, dec


full = {t: row(t)[0][2] for t in T}
rl, rm, ra, oa, dec = case("acc", full, bads={("bulk", 5, 2)})
check("acc: every type accepted at look 1, a bad sample after bulk's accepting look not counted; log reproduced (rc 0)",
      rl == 0 and rm == 0 and ra == 0 and "CERTIFICATE ACCEPTED" in oa and "every decision reproduced" in oa
      and dec.count(" 1 accept") == 7, oa + dec)
rl, rm, ra, oa, dec = case("cont", full, bads={("bulk", 0, 1)})
check("cont: bulk continue at look 1, accept at look 2 (rc 0)", ra == 0 and "VERDICT bulk ACCEPT 2" in oa
      and "bulk 1 continue" in dec and "bulk 2 accept" in dec and "every decision reproduced" in oa, oa + dec)
rl, rm, ra, oa, dec = case("stall", full, stalls={("R1", 0, 2)})
check("stall: a stall line in R1 counts bad, accepted at look 3 (rc 0)", ra == 0 and "VERDICT R1 ACCEPT 3" in oa
      and "R1 3 accept" in dec and "every decision reproduced" in oa, oa + dec)
rl, rm, ra, oa, dec = case("fut", full, bads={("L0", 0, 0), ("L0", 0, 1)})
check("fut: futility F1 in L0, the kit stopped there; the analysis fails L0 (rc 4), log reproduced",
      ra == 4 and "VERDICT L0 FAIL 1" in oa and "L0 F1 fail" in dec and "every decision reproduced" in oa
      and "CERTIFICATE NOT ACCEPTED: futility in L0" in oa, oa + dec)
rl, rm, ra, oa, dec = case("inc", dict(full, bulk=3))
check("inc: bulk with 3 of its 4 look-1 chunks undecided (rc 6)", ra == 6 and "VERDICT bulk UNDECIDED 3" in oa
      and "CERTIFICATE INCOMPLETE: undecided bulk" in oa, oa + dec)
A = f"{N}/acc"
t0 = open(f"{A}/looks/decisions.log").read()
open(f"{N}/decisions_changed.log", "w").write(t0.replace("bulk 1 accept", "bulk 2 accept"))
ra, oa = run([AN, TD, f"{A}/merged", "--sums", f"{A}/merged.SHA256SUMS", "--kit-log", f"{N}/decisions_changed.log"])
check("a kit log that names another accepting look: KIT-LOG MISMATCH (rc 5)", ra == 5 and "KIT-LOG MISMATCH: bulk" in oa, oa)


def tampered(name, fname, edit, resum):
    m = f"{N}/{name}"
    shutil.copytree(f"{A}/merged", m)
    os.chmod(f"{m}/{fname}", 0o644)
    raw = open(f"{m}/{fname}").read()
    open(f"{m}/{fname}", "w").write(edit(raw))
    sums = open(f"{A}/merged.SHA256SUMS").read()
    if resum:
        sums = "".join((hashlib.sha256(open(f"{m}/{fname}", "rb").read()).hexdigest() + "  " + fname + "\n") if l.endswith("  " + fname)
                       else l + "\n" for l in sums.splitlines())
    open(f"{m}.SHA256SUMS", "w").write(sums)
    return run([AN, TD, m, "--sums", f"{m}.SHA256SUMS", "--kit-log", f"{A}/looks/decisions.log"])


s1 = str(td["seed_base"] + td["seed_step_type"] * 3 + 1)
ra, oa = tampered("bad_seed", "c104_L2_c00001.jsonl", lambda r: r.replace(s1, str(int(s1) + 7), 1), True)
check("a record with a wrong seed (SUMS re-listed): VERIFICATION FAILURE (rc 3)", ra == 3 and "seed/s/type" in oa, oa)
ra, oa = tampered("after_sums", "c104_bulk_c00000.jsonl", lambda r: r.replace('"t_pw": 1.0', '"t_pw": 1.5', 1), False)
check("a file changed after the SUMS list: VERIFICATION FAILURE (rc 3)", ra == 3 and "sha256 differs" in oa, oa)
m = f"{N}/unlisted"
shutil.copytree(f"{A}/merged", m)
open(f"{m}.SHA256SUMS", "w").write("".join(l for l in open(f"{A}/merged.SHA256SUMS") if "c104_R0_c00001.jsonl" not in l))
ra, oa = run([AN, TD, m, "--sums", f"{m}.SHA256SUMS"])
check("a chunk file missing from the SUMS list: VERIFICATION FAILURE (rc 3)", ra == 3 and "not listed" in oa, oa)
D = f"{N}/det"
for b in (0, 1):
    os.makedirs(f"{D}/box{b}")
    open(f"{D}/box{b}/c104_R2_c00000.jsonl", "w").write("".join(json.dumps(rec("R2", 0, s, b == 1 and s == 3, False)) + "\n" for s in range(4)))
rm, om = run([MERGE, f"{D}/merged", f"{D}/machine00", f"{D}/machine01"])
check("copies that differ in a record field: the merge's determinism STOP (rc 8), nothing merged",
      rm == 8 and "differ outside t_pw/maxrss_mb" in om and not os.path.exists(f"{D}/merged"), om)
print(f"ancert: {sum(res)}/{len(res)} checks passed")
sys.exit(0 if all(res) else 1)
EOF
    ;;
  looktest)
    CMD2=${1:?CMD2_OUT}
    $PYB $C/kit/test_look_c104.py $C $CMD2 $RUN/looktest; echo "test_look_c104 rc=$?"
    $PYB $C/kit/verdict_c104.py C-LOOKTEST $RUN/gates_looktest $RUN/looktest/LOOKTEST_SUMMARY.tsv $C/c104_q/look_c104.py $RUN/looktest/design_LOOKTEST.json; echo "  C-LOOKTEST rc=$?"
    du -sh $RUN/looktest | cut -f1 ;;
  dryneg)
    N=$RUN/dryneg; [ -e $N ] && { echo "$N exists"; exit 5; }
    mkdir -p $N || exit 3; cd $TS || exit 2
    D=prereg_c104/pw_s3_c104_FINAL.json
    $PYB c104_q/box_gates_c104.py $D prereg_c104 "$BOXN" 0 res_c104 > $N/bg.out 2>&1 || true
    mkdir -p res_c104 && $PYB platform_record.py res_c104/platform_machine00.json && $PYB v1_replay_r.py 0.102 8 15 15 16 60 777 > res_c104/v1r_machine00.txt &&
      $PYB platform_record_r2.py res_c104/platform_r2_machine00.json && $PYB vrun_r2.py T v1_replay_r.py 0.102 8 15 15 16 60 777 > res_c104/v1r2_machine00.txt || exit 3
    $PYB c104_q/box_gates_c104.py $D prereg_c104 "$BOXN" 0 res_c104 > $N/bg.out 2>&1; echo "box gates rc=$?: $(awk '/^PASS|^FAIL/' $N/bg.out | cut -c1-90 | tr '\n' '|')"
    $PYB c104_q/check_gates_v2.py $D prereg_c104 --phase all --box "$BOXN" > $N/cg_all.out 2>&1; echo "check_gates_v2 --phase all --box $BOXN (the launcher's gate check) rc=$?: $(tail -1 $N/cg_all.out)"
    launch() { bash c104_q/c104_launch.sh 0 20 c104 > $N/launch_$1.out 2>&1; echo "$1: c104_launch rc=$? ($(tail -1 $N/launch_$1.out | cut -c1-160)); job list written: $([ -e res_c104/jobs_machine00_c104.txt ] && echo YES || echo no)"; }
    mutate() {  # mutate NAME PYTHON-SNIPPET: in a writable copy of prereg_c104/, a consistent re-registration, then a launch
      mv prereg_c104 $N/prereg.orig && cp -r $N/prereg.orig prereg_c104 && chmod -R u+w prereg_c104 || exit 3
      (cd prereg_c104 && $PYB -c "$2") || exit 3
      (cd prereg_c104 && $PYB -c 'import json, hashlib, os
d = json.load(open("pw_s3_c104_FINAL.json"))
for k in list(d["sha256"]):
    rel = k[len("prereg_c104/"):] if k.startswith("prereg_c104/") else k
    if k.startswith("prereg_c104/") or k.startswith("gates/"):
        if os.path.isfile(rel):
            d["sha256"][k] = hashlib.sha256(open(rel, "rb").read()).hexdigest()
        else:
            del d["sha256"][k]
            d["box_files"].pop(k, None)
json.dump(d, open("pw_s3_c104_FINAL.json", "w"))' &&
       sha256sum pw_s3_c104_FINAL.json | cut -d' ' -f1 > DESIGN_SHA256 &&
       sha256sum $(awk '{print $2}' $N/prereg.orig/ots_freeze/SHA256SUMS | while read -r f; do [ -f "$f" ] && echo "$f"; done) > ots_freeze/SHA256SUMS &&
       echo "TEST-NOT-STAMPED $(sha256sum < ots_freeze/SHA256SUMS | cut -c1-64)" > ots_freeze/SHA256SUMS.ots) || exit 3
      mv res_c104 $N/res_c104.keep
      launch $1
      awk '/^GATE|^GATES/' res_c104/launch_machine00.log 2>/dev/null | awk '!/: OK |DEFERRED/' | head -4 | cut -c1-200
      mv res_c104 $N/res_c104.$1 && mv $N/res_c104.keep res_c104
      mv prereg_c104 $N/prereg.$1 && mv $N/prereg.orig prereg_c104 || exit 3
    }
    L=$(jq -r .L $D)
    mutate missing_v6 "import os; os.rename('gates/C-V6@$L.txt', 'gates/C-V6@$L.txt.gone')"
    mutate fail_g1 "t = open('gates/C-G1.txt').read(); open('gates/C-G1.txt', 'w').write(t.replace('PASS C-G1', 'FAIL C-G1'))"
    echo "template diff of the gate list (names by program):"
    $PYB - $TPL $D <<'EOF'
import sys, re, json
t = open(sys.argv[1]).read(); d = json.load(open(sys.argv[2]))
sec8 = t[t.index("## 8. FINAL JSON and launch gates"):t.index("## 9.")]
tn = [x.replace("{{L}}", str(d["L"])) for x in re.findall(r"^\| (C-[A-Za-z0-9@{}]+) \|", sec8, re.M)]
ln = [g["name"] for g in d["launch_gates"]]
print(f"  template {len(tn)} names, list {len(ln)} names; only in the template: {sorted(set(tn) - set(ln))}; only in the list: "
      f"{sorted(set(ln) - set(tn))}; same order: {tn == ln}")
EOF
    ;;
  blind)
    echo "words flag / long / reach in the runner c104_q/ (the snapshot) outside the look program and the analysis program:"
    for f in $C/c104_q/*; do
      [ -f "$f" ] && [ "$(basename $f)" != look_c104.py ] && [ "$(basename $f)" != an_cert_c104.py ] || continue
      awk -v f="$(basename $f)" 'tolower($0) ~ /(^|[^a-z])(flag|flags|long|reach)([^a-z]|$)/ {printf "%s:%d: %s\n", f, FNR, substr($0, 1, 170)}' "$f"
    done ;;
  gatesA|gatesB|gatesC)
    R=${STEP#gates}; GK=$RUN/gate/kit16
    if [ ! -e $GK ]; then
      mkdir -p $RUN/gate && bash $C/gatekit/mk_gate_kit_c104.sh $GK 0.104 16 9798600000 GATE_M1=2 GATE_M3=2 GATE_MV=2 GATE_M34=1 GATE_MD=2 GATE_CAP=16 GATE_NW=4 GATE_RESERVE=0 GATE_WALL=300 GATE_WINDOW=560 GATE_FLOOR=1 GATE_V3L=8 GATE_V3N=2 GATE_V4N=1 GATE_SL=8 GATE_SC=60 GATE_SN=1 GATE_PAR=4 || exit 3
    fi
    [ -e $RUN/gate/run$R ] && { echo "$RUN/gate/run$R exists"; exit 5; }
    PSCHED_NOSCOPE=1 GATE_NOSCOPE=1 PWB_PY=$PY bash $GK/drive_gc104.sh $R $RUN/gate/run$R
    cat $RUN/gate/run$R/GATE_SUMMARY.txt ;;
  gatesv)
    GD=$RUN/gates; mkdir -p $GD || exit 3
    [ -e $GD/launch_gates_TEST.json ] && { echo "$GD/launch_gates_TEST.json exists"; exit 5; }
    $PYB - $GD $TPL $C <<'EOF' || exit 3
import json, sys, re, os, hashlib
gd, tpl, snap = sys.argv[1:4]
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
L, R = 16, 23
V3L, V3R, V3N, V4N, SL, SR, SC, SN = 8, 11, 2, 1, 8, 11, 60, 1
base, nb, ne = 9798700000, 8, 4
lkb, lke = "16,24,32:0,1,2", "8,12,16:0,0,1"
kit8, look8 = sha(f"{snap}/SHA256SUMS")[:8], sha(f"{snap}/c104_q/look_c104.py")[:8]
P = re.escape(f"q=0.104 L={L} R={R} Rm={R} mband={R + 1} eng=code_r2")
form = {"C-FREEZE": r"^PASS C-FREEZE reg=([0-9a-f]{64}) reg_ots=\1 kit=([0-9a-f]{64}) kit_ots=\2$",
        "C-SEED": f"^PASS C-SEED q=0\\.104 base={base} types=7 bulk_chunks={nb} edge_chunks={ne} overlaps=0$",
        "C-V1": f"^PASS C-V1 q=0\\.104 kit={kit8} geoms=8:11,16:23,24:35 eng=code_r2 types=7 identical=21/21 outs=[0-9a-f]{{16}}$",
        "C-V2": f"^PASS C-V2 q=0\\.104 kit={kit8} geoms=8:11,16:23,24:35 eng=code_r2 trials=30 seed=2102 mismatching=0 outs=[0-9a-f]{{16}}$",
        "C-V5r2": f"^PASS C-V5r2 q=0\\.104 kit={kit8} eng=code_r2 windows=6 worst=\\S+ tol=1e-10 outs=[0-9a-f]{{16}}$",
        "C-V6": f"^PASS C-V6 q=0\\.104 kit={kit8} geoms=8:11,16:23,24:35 eng=code_r2 types=7 decodes=6300 seed=6102 mismatches=0 outs=[0-9a-f]{{16}}$",
        "C-KITTEST": f"^PASS C-KITTEST kit={kit8} steps=(\\d+)/\\1$",
        "C-LOOKTEST": f"^PASS C-LOOKTEST look={look8} bulk={re.escape(lkb)} edge={re.escape(lke)} cases=(\\d+)/\\1$",
        "C-V3": (f"^PASS C-V3 q=0\\.104 L={V3L} R={V3R} mband={V3R + 1} eng=code_r2 runs={2 * V3N} rm={V3R},{V3L - 1} "
                 f"seeds=3110-{3110 + V3N - 1},3130-{3130 + V3N - 1} event_mismatches=0 window_mismatches=0 windows={18 * V3N}$"),
        "C-V4": (f"^PASS C-V4 q=0\\.104 L={V3L} R={V3R} Rm={V3R} mband={V3R + 1} eng=code_r2 blocks=8x8 samples={2 * V4N} "
                 f"seeds=4102,4104 block_event_mismatches=0 block_events={32 * V4N} invalid=0$"),
        f"C-V1F@{L}": f"^PASS C-V1F@{L} {P} lines=21 tree=([0-9a-f]{{16}}) base=\\1$",
        f"C-V6@{L}": f"^PASS C-V6@{L} {P} samples=21 mismatches=0$",
        "C-G1": f"^PASS C-G1 {P} equivalence=21/21$",
        "C-G2": f"^PASS C-G2 {P} resume=2/2$",
        "C-G3": f"^PASS C-G3 q=0\\.102 L={SL} R={SR} Rm={SR} mband={SR + 1} seed=9412404 cap={SC} n={SN} code_r2_allowed=yes$",
        f"C-G6@{L}": f"^PASS C-G6@{L} {P} K=3 types=7 samples=21 memorymax=\\d+(,\\d+){{6}}$",
        f"C-V1K3@{L}": f"^PASS C-V1K3@{L} {P} K=3 lines=21 boxes=2 hash=([0-9a-f]{{16}}) single=\\1$",
        "C-G8": f"^PASS C-G8 kit={kit8} stop=ok kill=ok$",
        "C-PINS": r"^PASS C-PINS box=[A-Za-z0-9-]+ tree=REDACTED_SHA freeze=REDACTED_SHA build=REDACTED_SHA$",
        "C-PLAT": r"^PASS C-PLAT box=[A-Za-z0-9-]+ platform=([0-9a-f]{8}) kit=\1 r2=([0-9a-f]{8}) kit_r2=\2$",
        "C-CAN": r"^PASS C-CAN box=[A-Za-z0-9-]+ canary=v1_replay_r q=0\.102 L=8 R=15 n=60 seed=777 v1r=ee9768c2 v1r2=c619cb73$"}
fix = {"C-V1": f"PASS C-V1 q=0.104 kit={kit8} geoms=8:11,16:23,24:35 eng=code_r2 types=7 identical=21/21 outs={'e' * 16}",
       "C-V2": f"PASS C-V2 q=0.104 kit={kit8} geoms=8:11,16:23,24:35 eng=code_r2 trials=30 seed=2102 mismatching=0 outs={'e' * 16}",
       "C-V5r2": f"PASS C-V5r2 q=0.104 kit={kit8} eng=code_r2 windows=6 worst=1e-13 tol=1e-10 outs={'e' * 16}",
       "C-V6": f"PASS C-V6 q=0.104 kit={kit8} geoms=8:11,16:23,24:35 eng=code_r2 types=7 decodes=6300 seed=6102 mismatches=0 outs={'e' * 16}",
       "C-KITTEST": f"PASS C-KITTEST kit={kit8} steps=30/30",
       "C-LOOKTEST": f"PASS C-LOOKTEST look={look8} bulk={lkb} edge={lke} cases=12/12"}
tt = open(tpl).read()
sec8 = tt[tt.index("## 8. FINAL JSON and launch gates"):tt.index("## 9.")]
rows = re.findall(r"^\| (C-[A-Za-z0-9@{}]+) \| ([^|]+) \| ([^|]+) \|$", sec8, re.M)
assert len(rows) == 21, len(rows)
gl = []
for name0, where, what in rows:
    name = name0.replace("{{L}}", str(L))
    box = where.strip().startswith("box")
    gl.append({"name": name, "aliases": {f"C-V1F@{L}": ["C-V1-final"], "C-G8": ["C-g8"]}.get(name, []),
               "file": f"gates_box/{{box}}/{name}.txt" if box else f"gates/{name}.txt", "phase": "pre",
               "scope": "box" if box else "run", "line": "first", "pass": form[name],
               "source": f"{os.path.basename(tpl)} Sec. 8 (TEST list at L {L}): {name}: | {name0} | {where.strip()} | {what.strip()[:120]} |"})
json.dump(gl, open(os.path.join(gd, "launch_gates_TEST.json"), "x"), indent=1)
for name, line in fix.items():
    assert re.fullmatch(form[name], line), (name, line)
    open(os.path.join(gd, name + ".txt"), "x").write(line + "\n")
    open(os.path.join(gd, name + ".evidence.txt"), "x").write(f"# TEST FIXTURE: the agreed form with TEST values; no gate ran: {line}\n")
M = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94"
T = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
sp = [{"span": t, "first": base + 10000 * i, "last": base + 10000 * i + (nb if t == "bulk" else ne) - 1, "clash": 0} for i, t in enumerate(T)]
k = [{"first": 1, "last": 9990000, "source": "TEST known range"}]
for p, cl in (("audit_TEST.json", []), ("audit_TEST_clash.json", ["record seed 9798710001 (L0) in /x/TEST.jsonl"])):
    json.dump({"spans": sp, "known_ranges": k, "clashes": cl, "verdict": "TEST"}, open(os.path.join(gd, p), "x"), indent=1)
for nm in ("reg_TEST.txt", "kit_TEST.txt"):                    # TEST manifests and proof-shaped stamps (never real stamps)
    open(os.path.join(gd, nm), "x").write(f"TEST manifest {nm}\n")
    h = hashlib.sha256(open(os.path.join(gd, nm), "rb").read()).digest()
    open(os.path.join(gd, nm + ".ots"), "xb").write(M + b"\x01\x08" + h + b"TEST")
open(os.path.join(gd, "kit_TEST_bad.txt.ots"), "xb").write(M + b"\x01\x08" + b"\x00" * 32 + b"TEST")
print(f"TEST list {len(gl)} gates (box {sum(1 for g in gl if g['scope'] == 'box')}); fixtures {sorted(fix)}")
EOF
    V="$PYB $C/kit/verdict_c104.py"
    A=$RUN/gate/runA; B=$RUN/gate/runB; CC=$RUN/gate/runC
    $V C-G6@16 $GD 0.104 16 9798600000 $A $B; echo "  rc=$?"
    $V C-V1K3@16 $GD 0.104 16 9798600000 $A $B; echo "  rc=$?"
    $V C-V1F@16 $GD 0.104 16 $A $B; echo "  rc=$?"
    $V C-V6@16 $GD 0.104 16 $A; echo "  rc=$?"
    $V C-V3 $GD 0.104 8 2 $CC; echo "  rc=$?"
    $V C-V4 $GD 0.104 8 1 $CC; echo "  rc=$?"
    $V C-G1 $GD 0.104 16 $CC; echo "  rc=$?"
    $V C-G2 $GD 0.104 16 $CC; echo "  rc=$?"
    $V C-G3 $GD 8 60 1 $CC; echo "  rc=$?"
    $V C-SEED $GD/clash $GD/audit_TEST_clash.json 0.104 9798700000 8 4 10000; echo "  rc=$? (3 expected: a clash)"
    $V C-SEED $GD $GD/audit_TEST.json 0.104 9798700000 8 4 10000; echo "  rc=$?"
    $V C-FREEZE $GD/fzbad $GD/reg_TEST.txt $GD/reg_TEST.txt.ots $GD/kit_TEST.txt $GD/kit_TEST_bad.txt.ots; echo "  rc=$? (3 expected: the kit stamp is not its manifest's)"
    $V C-FREEZE $GD $GD/reg_TEST.txt $GD/reg_TEST.txt.ots $GD/kit_TEST.txt $GD/kit_TEST.txt.ots; echo "  rc=$?"
    $PYB - $GD <<'EOF'
import json, re, sys
gd = sys.argv[1]
n = bad = 0
for e in json.load(open(gd + "/launch_gates_TEST.json")):
    if e["scope"] == "box":
        continue
    p = f"{gd}/{e['file'].split('/')[-1]}"
    try:
        line = open(p).readline().rstrip("\n")
    except OSError:
        line = "MISSING"
    ok = bool(re.fullmatch(e["pass"], line))
    n += 1; bad += not ok
    print(f"{e['name']}: TEST regex {'matches' if ok else 'NO MATCH'}: {line[:150]}")
print(f"gate files against the TEST list: {n - bad}/{n} match")
EOF
    ;;
  design)
    mkdir -p $T || exit 3
    $PYB $C/kit/make_c104_design.py --test $RUN || exit 3
    sim_sync $FINAL || exit 3
    jq -c '{name, q, L, R, chunk, n_max, looks_bulk: .looks.bulk, looks_L0: .looks.L0, seed_base, seed_step_type, memory_max_gb, nw_per_box, test_thresholds, halt: (.halt | del(.text))}' $FINAL
    echo "FINAL JSON bytes $(wc -c < $FINAL), box files $(jq '.box_files | length' $FINAL), launch gates $(jq '.launch_gates | length' $FINAL)" ;;
  launch)
    cd $T || exit 2
    ST=$RUN/looks_state; [ -e $ST ] && { echo "$ST exists"; exit 5; }
    D=prereg_c104/pw_s3_c104_FINAL.json
    bash c104_q/c104_launch.sh 0 1 c104 > $RUN/launch.out 2>&1 &
    lp=$!
    for i in $(seq 1 120); do
      sleep 4
      [ -d res_c104 ] && $PYB c104_q/look_c104.py $D res_c104 $ST >> $RUN/looks.out 2>&1
      [ -d $ST ] && mkdir -p res_c104/looks && for f in $ST/ACCEPT_* $ST/CONT_* $ST/FUTILE; do [ -e "$f" ] && cp "$f" res_c104/looks/; done
      kill -0 $lp 2>/dev/null || break
    done
    wait $lp; echo "c104_launch rc=$? (0: every type accepted; 6: FUTILE posted)"
    awk '/^GATES|^LOOK|^\[sched2\] done/' $RUN/launch.out res_c104/launch_machine00.log 2>/dev/null | cut -c1-200 | head -6
    echo "look decisions: $(awk 'NF == 4 {printf "%s %s %s; ", $2, $3, $4}' $ST/decisions.log 2>/dev/null)"
    echo "chunk files $(ls res_c104 | awk '/^c104_.*\.jsonl$/' | wc -l), complete $(for f in res_c104/c104_*.jsonl; do [ "$(wc -l < $f)" = 4 ] && echo x; done | wc -l)"
    $PYB c104_q/merge_c104.py $RUN/merged res_c104 > $RUN/merge.out 2>&1; echo "merge rc=$?: $(tail -1 $RUN/merge.out | cut -c1-160)"
    $PYB c104_q/an_cert_c104.py $D $RUN/merged --sums $RUN/merged.SHA256SUMS --kit-log $ST/decisions.log > $RUN/ancert.out 2>&1; echo "an_cert rc=$?: $(tail -1 $RUN/ancert.out | cut -c1-160)"
    awk '/^VERDICT|^kit log|^KIT-LOG/' $RUN/ancert.out ;;
  neg)
    N=$RUN/neg; [ -e $N ] && { echo "$N exists"; exit 5; }
    mkdir -p $N || exit 3; cd $T || exit 2
    D=prereg_c104/pw_s3_c104_FINAL.json
    launch() { bash c104_q/c104_launch.sh 0 1 ${2:-c104} > $N/launch_$1.out 2>&1; echo "$1: c104_launch rc=$? ($(tail -1 $N/launch_$1.out | cut -c1-160))"; }
    chmod u+w prereg_c104 prereg_c104/DESIGN_SHA256; cp prereg_c104/DESIGN_SHA256 $N/ds.bak; echo 0 > prereg_c104/DESIGN_SHA256; launch dsha; cp $N/ds.bak prereg_c104/DESIGN_SHA256; chmod a-w prereg_c104/DESIGN_SHA256
    cp res_c104/DESIGN_SHA $N/rs.bak; echo 0 > res_c104/DESIGN_SHA; launch resdir; cp $N/rs.bak res_c104/DESIGN_SHA
    cp c104_q/merge_c104.py $N/mb.bak; chmod u+w c104_q/merge_c104.py; echo "#" >> c104_q/merge_c104.py; launch boxfile; cp $N/mb.bak c104_q/merge_c104.py
    launch phase nosuchphase
    echo "test" > res_c104/KIT_FAULT_c104_bulk_c00001.jsonl; launch kitfault; mv res_c104/KIT_FAULT_c104_bulk_c00001.jsonl $N/kitfault_marker.txt
    mutate_prereg() {  # mutate_prereg NAME PYTHON-SNIPPET: in a writable copy of prereg_c104/, a consistent re-registration
      mv prereg_c104 $N/prereg.orig && cp -r $N/prereg.orig prereg_c104 && chmod -R u+w prereg_c104 || exit 3
      (cd prereg_c104 && $PYB -c "$2") || exit 3
      (cd prereg_c104 && $PYB -c 'import json, hashlib, os
d = json.load(open("pw_s3_c104_FINAL.json"))
for k in list(d["sha256"]):
    rel = k[len("prereg_c104/"):] if k.startswith("prereg_c104/") else k
    if k.startswith("prereg_c104/") or k.startswith("gates/"):
        if os.path.isfile(rel):
            d["sha256"][k] = hashlib.sha256(open(rel, "rb").read()).hexdigest()
        else:
            del d["sha256"][k]
            d["box_files"].pop(k, None)
json.dump(d, open("pw_s3_c104_FINAL.json", "w"))' &&
       sha256sum pw_s3_c104_FINAL.json | cut -d' ' -f1 > DESIGN_SHA256 &&
       sha256sum $(awk '{print $2}' $N/prereg.orig/ots_freeze/SHA256SUMS | while read -r f; do [ -f "$f" ] && echo "$f"; done) > ots_freeze/SHA256SUMS &&
       echo "TEST-NOT-STAMPED $(sha256sum < ots_freeze/SHA256SUMS | cut -c1-64)" > ots_freeze/SHA256SUMS.ots) || exit 3
      mv res_c104 $N/res_c104.keep
      launch $1
      awk '/^GATE|^GATES/' res_c104/launch_machine00.log 2>/dev/null | awk '!/: OK |DEFERRED/' | head -4 | cut -c1-200
      mv res_c104 $N/res_c104.$1 && mv $N/res_c104.keep res_c104
      mv prereg_c104 $N/prereg.$1 && mv $N/prereg.orig prereg_c104 || exit 3
    }
    mutate_prereg v6_fail "t = open('gates/C-V6@16.txt').read(); open('gates/C-V6@16.txt', 'w').write(t.replace('PASS C-V6', 'FAIL C-V6').replace('mismatches=0', 'mismatches=2'))"
    mutate_prereg g8_missing "import os; os.rename('gates/C-G8.txt', 'gates/C-G8.txt.gone')"
    mutate_prereg list_differs "import json; g = json.load(open('reg/launch_gates_TEST.json')); g[0]['pass'] = '^PASS C-FREEZE.*\$'; json.dump(g, open('reg/launch_gates_TEST.json', 'w'))"
    B0=$N/boxgates; mkdir -p $B0 && cp -r prereg_c104 $B0/prereg_c104 && chmod -R u+w $B0/prereg_c104 && cp -r res_c104 $B0/res_c104 || exit 3
    for f in $(awk '{print $2}' prereg_c104/pins/code_q103mpk2_20261106.SHA256SUMS); do mkdir -p "$B0/$(dirname $f)"; cp "$f" "$B0/$f" || exit 3; done
    bg() { $PYB c104_q/box_gates_c104.py $D $B0/prereg_c104 TESTBOX 0 $B0/res_c104 > $N/bg_$1.out 2>&1; echo "$1: box gates rc=$? $(awk '/^FAIL/' $N/bg_$1.out | cut -c1-150 | tr '\n' '|')"; }
    bg baseline
    chmod u+w $B0/cert_driver.py; echo "#" >> $B0/cert_driver.py; bg tree_file; cp cert_driver.py $B0/cert_driver.py
    cp $B0/res_c104/platform_machine00.json $N/plat.bak; jq '.numpy = "0.0"' $N/plat.bak > $B0/res_c104/platform_machine00.json; bg platform; cp $N/plat.bak $B0/res_c104/platform_machine00.json
    cp $B0/res_c104/v1r2_machine00.txt $N/v1r2.bak; echo x >> $B0/res_c104/v1r2_machine00.txt; bg canary_r2; cp $N/v1r2.bak $B0/res_c104/v1r2_machine00.txt
    bg restored_pass
    R2=$N/run2; mkdir -p $R2 && cp -r $C $R2/code_c104 && cp -r $RUN/canary $R2/canary && cp -r $RUN/gates $R2/gates && chmod -R u+w $R2/gates || exit 3
    $PYB -c 'import sys; p, q = sys.argv[1], sys.argv[2]; open(q, "w").write(open(p).read().replace("PASS C-V6", "FAIL C-V6", 1))' $RUN/gates/C-V6@16.txt $R2/gates/C-V6@16.txt
    $PYB $R2/code_c104/kit/make_c104_design.py --test $R2 > $N/design_fail.out 2>&1; echo "generator with a FAIL C-V6@16 verdict: rc=$? (8 expected); $(ls $R2/W/prereg_c104 2>/dev/null | awk '/FINAL/' | tr '\n' ' ')"
    $PYB $C/kit/make_c104_design.py --test $RUN > $N/design_again.out 2>&1; echo "make_c104_design.py --test again: rc=$? ($(tail -1 $N/design_again.out | cut -c1-140))"
    cp $C/kit/make_c104_design.py $N/make_c104_design.py; $PYB $N/make_c104_design.py --test $RUN > $N/design_outside.out 2>&1; echo "generator outside the snapshot: rc=$? ($(tail -1 $N/design_outside.out | cut -c1-140))"
    jq '.seed_step_type = 3' $D > $N/design_step.json
    $PYB c104_q/make_c104_jobs.py $N/design_step.json $N/jobs_step.txt > $N/jobs_step.out 2>&1; echo "make_c104_jobs with seed step 3 under the chunks: rc=$? ($(tail -1 $N/jobs_step.out | cut -c1-120))"
    launch restored ;;
  regages)
    RG=REDACTED_PATH/reg104/test_fill_3/REG_q104_v1.md
    $PYB $C/kit/make_c104_design.py --check-reg-ages $RG; echo "  rc=$? (0 expected)"
    [ -e $RUN/reg_ages_bad.md ] && { echo "$RUN/reg_ages_bad.md exists"; exit 5; }
    sed 's/session table is older than 1 h/session table is older than 2 h/' $RG > $RUN/reg_ages_bad.md || exit 3
    $PYB $C/kit/make_c104_design.py --check-reg-ages $RUN/reg_ages_bad.md; echo "  rc=$? (8 expected)" ;;
  summary)
    $PYB - $RUN $C/SHA256SUMS $MB/test/logs <<'EOF'
import sys, os, re, hashlib
run, sums, logs = sys.argv[1:4]
r = os.path.basename(run)
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
ok_known_blind = {"merge_c104.py", "sched_c104.py"}


def blind(t):
    hits = {l.split(":")[0] for l in t.splitlines()[1:] if ":" in l}
    return hits <= ok_known_blind


C = {"snap": lambda t: "snapshot " in t and "SHA256SUMS" in t,
     "canary": lambda t: "v1r_main.txt PASS" in t and "v1r2_main.txt PASS" in t,
     "g8": lambda t: "C-G8 rc=0" in t,
     "synfix": lambda t: "TEST list 21 gates" in t,
     "synthetic": lambda t: "GATES OK 18/18 required (phase pre)" in t and "TEST-NOT-A-REGISTRATION written" in t,
     "jobs": lambda t: "job lines (seeds, names, fields, MemoryMax): PASS" in t and "union = list: yes" in t,
     "ancert": lambda t: bool(re.search(r"^ancert: (\d+)/\1 checks passed$", t, re.M)),
     "looktest": lambda t: "test_look_c104 rc=0" in t and "C-LOOKTEST rc=0" in t,
     "regages": lambda t: "rc=0 (0 expected)" in t and "rc=8 (8 expected)" in t,
     "dryneg": lambda t: ("GATES OK 21/21" in t and "missing_v6: c104_launch rc=7" in t and "fail_g1: c104_launch rc=7" in t
                          and "same order: True" in t),
     "blind": blind,
     "gatesA": lambda t: "SUMMARY checks ok" in t,
     "gatesB": lambda t: "SUMMARY checks ok" in t,
     "gatesC": lambda t: "SUMMARY checks ok" in t,
     "gatesv": lambda t: (t.count("  rc=0") == 11 and t.count("rc=3 (3 expected") == 2
                          and bool(re.search(r"gate files against the TEST list: (\d+)/\1 match", t))),
     "design": lambda t: "GATES OK 18/18 required (phase pre)" in t and "TEST-NOT-A-REGISTRATION written" in t,
     "launch": lambda t: ("merge rc=0" in t and "every decision reproduced" in t
                          and bool(re.search(r"an_cert rc=(0|4|6):", t)) and bool(re.search(r"c104_launch rc=(0|6) ", t))),
     "neg": lambda t: (all(f"{x}: c104_launch rc=" in t and f"{x}: c104_launch rc=0" not in t
                           for x in ("dsha", "resdir", "boxfile", "phase", "kitfault", "v6_fail", "g8_missing", "list_differs"))
                       and "baseline: box gates rc=0" in t and "restored_pass: box gates rc=0" in t
                       and all(f"{x}: box gates rc=0" not in t for x in ("tree_file", "platform", "canary_r2"))
                       and "rc=8 (8 expected)" in t and "--test again: rc=0" not in t and "outside the snapshot: rc=0" not in t
                       and "under the chunks: rc=0" not in t)}
rows = []
for st, chk in C.items():
    p = os.path.join(logs, f"{r}_{st}.out")
    g = p + ".guard"
    if not os.path.isfile(p):
        rows.append((st, "missing", "FAIL"))
        continue
    t = open(p).read()
    m = re.search(r"command exited (\d+)", open(g).read()) if os.path.isfile(g) else None
    rc = m.group(1) if m else "none"
    rows.append((st, rc, "ok" if rc == "0" and chk(t) else "FAIL"))
out = os.path.join(run, "KITTEST_SUMMARY.tsv")
with open(out, "x") as f:
    f.write(f"#snapshot\tsha256={sha(sums)}\n" + "".join(f"{a}\t{b}\t{c}\n" for a, b, c in rows))
print(open(out).read().rstrip())
print(f"KITTEST summary {out}: {sum(1 for x in rows if x[2] == 'ok')}/{len(rows)} steps ok")
EOF
    $PYB $C/kit/verdict_c104.py C-KITTEST $RUN/gates_kittest $RUN/KITTEST_SUMMARY.tsv $C/SHA256SUMS; echo "  C-KITTEST rc=$?" ;;
  *) echo "unknown step"; exit 2 ;;
esac
