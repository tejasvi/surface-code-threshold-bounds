"""REDACTED_NAME desk (written by successor REDACTED_NAME): test of kit/verdict_c105_v2.py's part 2 (rows 6, 7, 11-15) on synthetic raw
outputs written here in the layouts its docstring names (TEST values only), with a PASS case and planted FAIL cases per
gate; plus part-1 smoke checks under v2 (C-SEED PASS on the earlier TEST seed record, a C-FREEZE FAIL) and an unknown gate
(exit 2, no file). SNAP_SUMS = code_c2/SHA256SUMS stands in for the certificate snapshot's list.
usage: test_verdict_c105_v2.py OUT_DIR      (OUT_DIR must not exist; the only folder written)"""
import hashlib, json, os, subprocess, sys

MB = "REDACTED_PATH/cert105"
OUT = os.path.abspath(sys.argv[1])
assert OUT.startswith(MB + "/") and not os.path.exists(OUT)
os.makedirs(OUT)
PY, V = sys.executable, f"{MB}/kit/verdict_c105_v2.py"
SS = f"{MB}/code_c2/SHA256SUMS"
SNAP = os.path.realpath(os.path.dirname(SS))
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()  # noqa: E731
TY = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
fails, n = [], 0


def w(rel, text):
    p = f"{OUT}/{rel}"
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "x") as f:
        f.write(text)
    return p


def vrun(name, gate, *args, want):
    global n
    n += 1
    od = f"{OUT}/v_{name.split()[0]}"
    r = subprocess.run([PY, "-I", "-B", V, gate, od] + [str(x) for x in args], capture_output=True, text=True)
    vp = f"{od}/{gate}.txt"
    line = open(vp).readline().strip() if os.path.isfile(vp) else (r.stdout + r.stderr).strip()[-160:]
    base = gate.split("@")[0]
    ok = {"PASS": r.returncode == 0 and line.startswith(f"PASS {base} "),          # a FAIL line may name the full gate (@kind)
          "FAIL": r.returncode == 3 and (line.startswith(f"FAIL {base} ") or line.startswith(f"FAIL {gate} ")),
          "EXIT2": r.returncode == 2 and not os.path.exists(vp)}[want]
    print(("PASS " if ok else "FAIL ") + f"{name}: want {want}, got: {line[:170]}")
    if not ok:
        fails.append(name)


SNAPTXT = f"snapshot sha256={sha(SS)}\n"


def vsuite(d, v1guard="ok", v2side_bad=False, v6side_frames=("L", "R", "bulk")):
    w(f"{d}/vs/SNAPSHOT.txt", SNAPTXT)

    def job(name, lines, guard="ok"):
        w(f"{d}/vs/{name}.txt", "".join(l + "\n" for l in lines))
        w(f"{d}/vs/{name}.txt.cmd", f"python -I -B {SNAP}/vrun_r2.py T TEST {name}\n")
        w(f"{d}/vs/{name}.txt.guard", "TEST\n" + ("2026-11-26T00:00:00Z command exited 0: guard exits\n" if guard == "ok" else "killed\n"))
    for L, R in ((8, 11), (16, 23), (24, 35)):
        job(f"V1_L{L}", [f"V1 q=0.105 L={L} R={R} (vrun_r2 T): 7/7 types identical (post3rc a == b == post3r), 0 mismatches"],
            v1guard if L == 16 else "ok")
        job(f"V2_L{L}", ["V2 mismatching trials: 0 of 10"])
    job("V5r2", ["n=17 q=0.105 closed-left=0: TEST"] + [f"n={k} q=0.104 closed-left=1: TEST" for k in range(5)]
        + ["V5r2 worst 3.1e-12 max |P_r2 - P_nd| 3.1e-12"])
    job("V6_L8", [f"V6 q=0.105 L=8 R=11 Rm=11 mband=12 types={TY} samples/type=100: 700 decodes compared; output mismatches 0, "
                  "weight mismatches 0, flag/nres mismatches 0"])
    for L, R in ((16, 23), (24, 35)):
        for t in TY:
            job(f"V6_L{L}_{t}", [f"V6 q=0.105 L={L} R={R} Rm={R} mband={R + 1} types={[t]} samples/type=100: 400 decodes "
                                 "compared; output mismatches 0, weight mismatches 0, flag/nres mismatches 0"])
    tg = {"L": "L0,L1,L2,bulk", "R": "R0,R1,R2,bulk", "bulk": "bulk"}
    s = [f"V2-side q=0.105 L=16 R=23 Rm=23 mband=24 frame={f} targets={tg[f]} seed=2102: mismatching trials "
         f"{1 if v2side_bad and f == 'R' else 0} of 10" for f in ("L", "R", "bulk")]
    s += [f"V5r2-side q=0.105 L=5 R=6 Rm={rm} mband=7 frame=L targets=L0,L1,L2,bulk samples=3 seed=5102: windows 40, edges 900, "
          f"worst 2.0e-12 (tol 1e-10)" for rm in (6, 4)]
    s += [f"V6-side q=0.105 L=16 R=23 Rm=23 mband=24 frame={f} targets={tg[f]} samples=20 seed=6102: 80 decodes compared; output "
          "mismatches 0, weight mismatches 0, flag/nres mismatches 0; long/reach differences (E-dependent, informational) 3"
          for f in v6side_frames]
    w(f"{d}/side/side.out", "".join(l + "\n" for l in s))
    return f"{OUT}/{d}/vs", f"{OUT}/{d}/side"


vs, sd = vsuite("r6ok")
for g in ("C-V1", "C-V2", "C-V5r2", "C-V6"):
    vrun(f"{g}-ok", g, vs, sd, SS, want="PASS")
vs, sd = vsuite("r6bad", v1guard="bad", v2side_bad=True, v6side_frames=("L", "R"))
vrun("C-V1-guard a guard log not ending well", "C-V1", vs, sd, SS, want="FAIL")
vrun("C-V2-side a side mismatch", "C-V2", vs, sd, SS, want="FAIL")
vrun("C-V6-side no bulk side frame", "C-V6", vs, sd, SS, want="FAIL")


def runc(d, v3em=0, v4side=0):
    w(f"{d}/SNAPSHOT.txt", SNAPTXT)
    for pre, rm in (("v3a", 35), ("v3b", 23)):
        for k in range(2):
            w(f"{d}/gC/out/{pre}-{k}.out", f"V3 S3' q=0.105 L=24 R=35 Rm={rm} mband=36 n=1: event mismatches "
              f"{v3em if (pre, k) == ('v3b', 1) else 0}, window-output mismatches 0 (of 9), bad 0\n")
    for nm in ("v4-c0", "v4-c1"):
        w(f"{d}/gC/out/{nm}.out", "V4 S3' q=0.105 L=24 R=35 Rm=35 mband=36 code 8x8 blocks, n=10: block-event mismatches 0 of 640 "
                                  "(bad 3); invalid full corrections 0 of 10\n")
    w(f"{d}/side/s3.out", "".join(f"V3-side S3' q=0.105 L=24 R=35 Rm=35 mband=36 frame={f} targets={t} n=4 seed=3150: event "
                                  f"mismatches 0, window-output mismatches 0 (of 36), bad 0\n"
                                  for f, t in (("L", "L0,L1,L2,bulk"), ("R", "R0,R1,R2,bulk"))))
    w(f"{d}/side/s4.out", f"V4-side S3' q=0.105 L=24 R=35 Rm=35 mband=36 code 12x8 blocks, frames L and R, n=4 seed=4150: "
                          f"block-event mismatches {v4side} of 256 (bad 2); invalid full corrections 0 of 4\n")
    return f"{OUT}/{d}", f"{OUT}/{d}/side"


rc, sd = runc("r7ok")
vrun("C-V3-ok", "C-V3", 24, 2, rc, sd, SS, want="PASS")
vrun("C-V4-ok", "C-V4", 24, 10, rc, sd, SS, want="PASS")
rc, sd = runc("r7bad", v3em=1, v4side=1)
vrun("C-V3-event an event mismatch", "C-V3", 24, 2, rc, sd, SS, want="FAIL")
vrun("C-V4-side a side mismatch", "C-V4", 24, 10, rc, sd, SS, want="FAIL")


def plan(rel, L, R, counts):
    dr = [{"set": s, "targets": ["x"]} for s, c in enumerate(counts) for _ in range(c)]
    w(rel, json.dumps({"geo": 0, "L": L, "R": R, "q": 0.105, "draws": dr}))


def cmpout(rel, g, L, R, tg, mism):
    t = sum(tg)
    s = f"files: TEST\ngeo {g} (L {L}, R {R}): targets {t}, joint present {t}, single present {t}; mismatches {sum(mism)}\n"
    s += "".join(f"  set {i}: targets {a}, mismatches {b}\n" for i, (a, b) in enumerate(zip(tg, mism)))
    s += f"K1 geo {g}: " + ("PASS (0 mismatches)" if not sum(mism) else f"KILL ({sum(mism)} mismatches)") + "\n"
    w(rel, s)


for d, mm in (("r11ok", [0] * 5), ("r11bad", [0, 0, 1, 0, 0])):
    w(f"{d}/SNAPSHOT.txt", SNAPTXT)
    for g, (L, R) in enumerate([(16, 23), (24, 35)]):
        plan(f"{d}/plan_g{g}.json", L, R, [200, 200, 280, 280, 200])
        cmpout(f"{d}/cmp_g{g}.out", g, L, R, [800, 800, 560, 560, 200], mm if g == 1 else [0] * 5)
for g in ("C-S1-G1", "C-S1-G2", "C-S1-G3"):
    vrun(f"{g}-ok", g, f"{OUT}/r11ok", SS, want="PASS")
vrun("C-S1-G2-mism a mismatch in set 2", "C-S1-G2", f"{OUT}/r11bad", SS, want="FAIL")
for d, bulk in (("r12ok", 10), ("r12bad", 9)):
    w(f"{d}/SNAPSHOT.txt", SNAPTXT)
    plan(f"{d}/plan_b1.json", 40, 59, [20, 20, 28, 28, bulk])
    cmpout(f"{d}/cmp_b1.out", 0, 40, 59, [80, 80, 56, 56, bulk], [0] * 5)
vrun("C-S1-B1-ok", "C-S1-B1", 40, f"{OUT}/r12ok", SS, want="PASS")
vrun("C-S1-B1-bulk 9 bulk-only draws", "C-S1-B1", 40, f"{OUT}/r12bad", SS, want="FAIL")


def rec(frame, targets, mr, tpw, **kw):
    return json.dumps(dict({"q": 0.105, "L": 40, "R": 59, "Rm": 59, "mband": 60, "frame": frame, "targets": targets, "eng": "code_r2",
                            "maxrss_mb": mr, "t_pw": tpw}, **kw)) + "\n"


FT = {"L": ["L0", "L1", "L2", "bulk"], "R": ["R0", "R1", "R2", "bulk"]}
for d, uni in (("r13ok", None), ("r13bad", "full")):
    w(f"{d}/b2_bulk-only.jsonl", rec("bulk", ["bulk"], 50000, 300.0) * 3)
    for k in ("L", "R"):
        w(f"{d}/b2_{k}-full.jsonl", rec(k, FT[k], 90000, 800.0) * 3)
        w(f"{d}/b2_{k}-riderless.jsonl", rec(k, FT[k][:3], 85000, 700.0) * 3)
        w(f"{d}/b2_{k}-union.jsonl", rec(k, FT[k] if uni == "full" and k == "L" else [FT[k][2], "bulk"], 60000, 400.0) * 3)
for k in ("bulk", "L", "R"):
    vrun(f"C-S1-B2@{k}-ok", f"C-S1-B2@{k}", 40, f"{OUT}/r13ok", want="PASS")
vrun("C-S1-B2@L-union a union record with the full list", "C-S1-B2@L", 40, f"{OUT}/r13bad", want="FAIL")
for d, fl in (("r14ok", 100.0), ("r14bad", 200.0)):
    for t, tp in zip(TY, (50.0, 60.0, 70.0, 60.0, 60.0, 70.0, 60.0)):
        w(f"{d}/k2_{t}.jsonl", json.dumps({"q": 0.105, "L": 40, "R": 59, "type": t, "t_pw": tp, "maxrss_mb": 900}) + "\n")
    w(f"{d}/k2_L_frame.jsonl", rec("L", FT["L"], 1000, fl))
    w(f"{d}/k2_R_frame.jsonl", rec("R", FT["R"], 1000, 110.0))
vrun("C-S1-K2-ok", "C-S1-K2", 40, 37, f"{OUT}/r14ok", want="PASS")
vrun("C-S1-K2-ratio a frame ratio above 0.75", "C-S1-K2", 40, 37, f"{OUT}/r14bad", want="FAIL")
for d, eq in (("r15ok", "21/21"), ("r15bad", "20/21")):
    w(f"{d}/drvgate/DRV_GATE.txt", f"TEST\ndrv gate q=0.105 L=40 R=59 engine code_r2 kind frames: equivalence {eq}, resume 2/2, "
                                   "TEST: PASS\n")
    w(f"{d}/stallgate/STALL_GATE.txt", "stall gate V4 q=0.102 L=24 R=35 seed 9412404 cap 600s: code_r2 3/3 done, nd_kw_c 3/3 "
                                       "done; TEST: code_r2 allowed: yes\n")
vrun("C-G1-ok", "C-G1", 40, f"{OUT}/r15ok", want="PASS")
vrun("C-G2-ok", "C-G2", 40, f"{OUT}/r15ok", want="PASS")
vrun("C-G1-eq equivalence 20/21", "C-G1", 40, f"{OUT}/r15bad", want="FAIL")
vrun("C-G3-ok", "C-G3", 24, 600, 3, f"{OUT}/r15ok", want="PASS")
G8 = {"ok": "exits=0 0 0 0\tlines=4\tstall=0\tkf_rows=0\tkf_files=0", "F1": "exits=5 5 5 5\tlines=0\tstall=0\tkf_rows=1\tkf_files=1",
      "F2": "exits=5 5 5 5\tlines=0\tstall=0\tkf_rows=1\tkf_files=1", "F2b": "exits=5 5 5 5\tlines=0\tstall=0\tkf_rows=1\tkf_files=1",
      "F3": "exits=0 0 0 0\tstall=3\tkf_rows=0\tkf_files=0\tstall_limit=yes",
      "kill": "sample_wd=1\trerun_wd=1\tjob_wd=1\tstall=2\tstall_want=2\tkf_rows=0\tunits_left=0"}
for d, f2b in (("g8ok", G8["F2b"]), ("g8bad", G8["F2b"].replace("kf_rows=1", "kf_rows=0"))):
    w(f"{d}/g8_summary.tsv", f"#snapshot\tsha256={sha(SS)}\n" + "".join(f"{c}\t{f2b if c == 'F2b' else v}\n" for c, v in G8.items()))
vrun("C-G8-ok", "C-G8", f"{OUT}/g8ok", SS, want="PASS")
vrun("C-G8-F2b a kit-fault case without its row", "C-G8", f"{OUT}/g8bad", SS, want="FAIL")
RN = f"{MB}/w2runs"
vrun("P1-seed part 1 under v2: C-SEED", "C-SEED", f"{RN}/tv1_1/seed_record_TEST.json", f"{RN}/tg4_3/run_ok/decide.txt", want="PASS")
vrun("P1-freeze part 1 under v2: C-FREEZE without C-LEAN tokens", "C-FREEZE", f"{RN}/tv1_1/reg/SHA256SUMS_TEST_reg.txt",
     f"{RN}/tv1_1/kman/SHA256SUMS_TEST_kit.txt", f"{RN}/tv1_1/cl4.txt", want="FAIL")
vrun("U an unknown gate", "C-NONE", want="EXIT2")
print(f"checks {n}, fails {len(fails)}")
print("TEST VERDICT C105 V2: " + ("PASS" if not fails else "FAIL " + "; ".join(fails)))
sys.exit(1 if fails else 0)
