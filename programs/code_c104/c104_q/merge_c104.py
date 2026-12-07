"""Merge of the pulled per-box result dirs of the q = .104 certificate into the input of its look program (REG_q104
Sec. 2 and 6: the merge program, pinned by sha in the FINAL; m1's record-wise check): the Stage 2 s2_q/merge_s2.py
(code_s2; the pilot's blind merge, REDACTED_NAME B4.108 m1) with the certificate's file names.  As the pilot's, it prints,
logs and tallies no count, rate or field value of a record; records are parsed only to compare the copies of one chunk
file, as the look program parses them (REG_q104 Sec. 6: a difference outside t_pw and maxrss_mb = determinism STOP).
- Every file c104_<type>_c<chunk:05d>.jsonl of every BOXDIR is read as bytes and cut after its last newline
  (a partial last line, from a killed or preempted run, is dropped); other names are listed as ignored.
- One copy per name goes to OUTDIR: when all copies are byte-identical, that one; otherwise the copy with the most lines
  (ties: the first BOXDIR in argument order), and only if every other copy agrees with it record by record: each line of
  the other copy, keyed by its (seed, s), must have a line with that key in the kept copy that is equal on every field
  except t_pw and maxrss_mb (a difference in those fields alone counts the sample once, as replay_q.py compares); a line
  that is not a JSON object with seed and s must stand byte-identical at the same line of the kept copy.  So a shorter
  copy (an interrupted attempt) and a copy whose timings differ both agree.
- Any other difference is a determinism failure: the merge prints "copies of <file> differ outside t_pw/maxrss_mb at
  line N (copy in <dir>)" for the first such line of each disagreeing copy, writes no OUTDIR and no SUMS file (so
  no look runs on a partial merge), records those lines in OUTDIR.MERGE.txt and exits 8 (REG_q104 Sec. 6: the
  determinism STOP).  No field name and no value is printed.
- The other copies of an agreeing set are kept sealed in OUTDIR.dups/<i>_<dir>/ with OUTDIR.dups/SHA256SUMS (for a
  determinism review); they never reach the look program.
- OUTDIR.SHA256SUMS lists every file of OUTDIR (sha256sum format, bare names), the merged input of the look program.
- The run records of each dir (watchdog.log, stall_lines.log, attempts/*.txt, launch_box*.log, guard_box*.log,
  STALL_LIMIT*, KIT_FAULT_*) are copied to OUTDIR.run_records/<i>_<dir>/ (operations; stall-line events stay visible).
- OUTDIR.MERGE.txt holds the counts printed here.  Every written file is made read-only.  OUTDIR and its siblings must
  not exist.  Exit 0 when every set of copies agrees; 8 on a determinism failure; 2 on a usage or existence error.
usage: merge_c104.py OUTDIR BOXDIR..."""
import sys, os, re, glob, json, shutil, hashlib

if len(sys.argv) < 3:
    print(__doc__.rsplit("usage: ", 1)[1]); sys.exit(2)
out, dirs = os.path.abspath(sys.argv[1]), sys.argv[2:]
side = [out, out + ".SHA256SUMS", out + ".dups", out + ".run_records", out + ".MERGE.txt"]
if any(os.path.exists(p) for p in side):
    print("REFUSED: exists:", [p for p in side if os.path.exists(p)]); sys.exit(2)
NAME = re.compile(r"^c104_[A-Za-z0-9]+_c\d{5}\.jsonl$")
IGNORE = ("t_pw", "maxrss_mb")


def keyed(data):
    """[(key, normal form)] per line: a record keyed by (seed, s) without t_pw and maxrss_mb, any other line by its index"""
    rows = []
    for i, line in enumerate(data.split(b"\n")[:-1]):
        try:
            d = json.loads(line)
        except ValueError:
            d = None
        if isinstance(d, dict) and "seed" in d and "s" in d:
            rows.append((("rec", repr(d["seed"]), repr(d["s"])),
                         json.dumps({k: v for k, v in d.items() if k not in IGNORE}, sort_keys=True)))
        else:
            rows.append((("raw", i), line))
    return rows


copies, ignored = {}, []
for i, d in enumerate(dirs):
    for p in sorted(glob.glob(os.path.join(d, "*.jsonl"))):
        n = os.path.basename(p)
        if not NAME.match(n):
            ignored.append(p)
            continue
        with open(p, "rb") as f:
            b = f.read()
        copies.setdefault(n, []).append((i, d, b[:b.rfind(b"\n") + 1]))
plan, fails, n_multi, n_same, n_agree = {}, [], 0, 0, 0
for n, cs in sorted(copies.items()):
    best = cs[0]
    for c in cs[1:]:
        if c[2].count(b"\n") > best[2].count(b"\n"):
            best = c
    others = [c for c in cs if c is not best and c[2] != best[2]]
    if len(cs) > 1:
        n_multi += 1
        if not others:
            n_same += 1
    if others:
        kept = {}
        for k, v in keyed(best[2]):
            kept.setdefault(k, set()).add(v)
        bad = False
        for c in others:
            for ln, (k, v) in enumerate(keyed(c[2]), 1):
                if v not in kept.get(k, ()):
                    fails.append(f"copies of {n} differ outside t_pw/maxrss_mb at line {ln} (copy in {c[1]})")
                    bad = True
                    break
        if not bad:
            n_agree += 1
    plan[n] = (best, others)
if fails:
    msg = (f"merge: DETERMINISM FAILURE in {len(fails)} copies ({len(copies)} chunk files from {len(dirs)} dirs); nothing "
           f"written to {out} and no SUMS file (REG_q104 Sec. 6: the determinism STOP)")
    with open(out + ".MERGE.txt", "x") as f:
        f.write("".join(x + "\n" for x in fails) + msg + "\n")
    print("\n".join(fails))
    print(msg)
    sys.exit(8)
os.makedirs(out)
sums, dsums, n_sealed = [], [], 0
for n, (best, others) in sorted(plan.items()):
    for c in others:
        q = os.path.join(out + ".dups", f"{c[0]:02d}_{os.path.basename(os.path.normpath(c[1]))}", n)
        os.makedirs(os.path.dirname(q), exist_ok=True)
        with open(q, "xb") as f:
            f.write(c[2])
        os.chmod(q, 0o444)
        dsums.append(f"{hashlib.sha256(c[2]).hexdigest()}  {os.path.relpath(q, out + '.dups')}\n")
        n_sealed += 1
    p = os.path.join(out, n)
    with open(p, "xb") as f:
        f.write(best[2])
    os.chmod(p, 0o444)
    sums.append(f"{hashlib.sha256(best[2]).hexdigest()}  {n}\n")
with open(out + ".SHA256SUMS", "x") as f:
    f.writelines(sums)
os.chmod(out + ".SHA256SUMS", 0o444)
if dsums:
    with open(os.path.join(out + ".dups", "SHA256SUMS"), "x") as f:
        f.writelines(dsums)
nrec = 0
for i, d in enumerate(dirs):
    recs = [p for p in [os.path.join(d, "watchdog.log"), os.path.join(d, "stall_lines.log")] +
            glob.glob(os.path.join(d, "attempts", "*.txt")) + glob.glob(os.path.join(d, "launch_box*.log")) +
            glob.glob(os.path.join(d, "guard_box*.log")) + glob.glob(os.path.join(d, "STALL_LIMIT*")) +
            glob.glob(os.path.join(d, "KIT_FAULT_*")) if os.path.isfile(p)]
    for p in recs:
        q = os.path.join(out + ".run_records", f"{i:02d}_{os.path.basename(os.path.normpath(d))}", os.path.relpath(p, d))
        os.makedirs(os.path.dirname(q), exist_ok=True)
        shutil.copyfile(p, q)
        nrec += 1
msg = (f"merge: {len(copies)} chunk files from {len(dirs)} dirs written to {out} (listed in {os.path.basename(out)}.SHA256SUMS); "
       f"{n_multi} with copies in > 1 dir ({n_same} byte-identical, {n_agree} agreeing record by record outside t_pw/maxrss_mb: "
       f"the longest kept, {n_sealed} other copies sealed in {os.path.basename(out)}.dups/); {nrec} run-record files; "
       f"{len(ignored)} other .jsonl names ignored")
with open(out + ".MERGE.txt", "x") as f:
    f.write(msg + "\n" + "".join(f"ignored {p}\n" for p in ignored))
print(msg)
sys.exit(0)
