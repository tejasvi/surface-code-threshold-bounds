"""verdict_rp105_v1.py (REDACTED_NAME desk, written by successor REDACTED_NAME; REDACTED_NAME's word 2026-12-01): the verdict of the q = .105
replay session (REG fill #3 Sec. 7 l.548-551) from REDACTED_NAME's pull of the replay box. Read only; prints, writes nothing.
Inputs: the kit's REPLAY_LIST.txt (lines NAME CHUNK S KIND WHY SHA256), the pulled RUN dir (box_rp105.sh's SNAPSHOT.txt,
jobs_replay.tsv, rc_jobs_replay.tsv, NAME.out, NAME.err), RESDIR and its SUMS (the merged chunk files the list names), the
dealing queue dir (master job files box<B>.jobs) and the box table (NAME ZONE B ...), and BOX, the replay box.
Checks, for every list line:
- the chunk's SUMS entry equals the line's sha256, and the RESDIR file has that sha256;
- the chunk's producer (the box whose master job file deals it, named by the box table) is not BOX (REFUSED, exit 3);
- rc_jobs_replay.tsv holds "NAME<TAB>0" exactly once; NAME.out holds exactly one line "s S: MATCH (...)" for the line's S,
  no other "s N:" line, and the summary "replay <path> sha256 <first 8 of SHA256> frame KIND targets <the chunk's
  targets> seed <the chunk's seed>: 1 MATCH, 0 DIFF, 0 stall lines not replayed";
and SNAPSHOT.txt names the pinned snapshot list, s1replay.py and s1drv.py shas and the list's sha256, with one job per line.
Verdict line, last:
- "REPLAYS PASS replays=N/N match=N diff=0 bad=B spot=S box=BOX snapshot=<8> list=<8>" (exit 0);
- "DETERMINISM STOP: ..." when any replayed draw printed DIFF (exit 1): REG Sec. 7, no certificate is issued;
- "REPLAYS INCOMPLETE: ..." when no DIFF was printed but a job is missing, failed or malformed (exit 2): rerun, no verdict;
- "REFUSED: ..." on an input or plan error (a producer box, a sha, the snapshot) (exit 3).
usage: verdict_rp105_v1.py REPLAY_LIST RUN_DIR RESDIR SUMS QUEUE_DIR BOXES_TABLE BOX"""
import sys, os, re, json, glob, hashlib

SNAP_SUMS = "REDACTED_SHA256"
S1REPLAY = "REDACTED_SHA256"
S1DRV = "REDACTED_SHA256"


def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


def main():
    a = sys.argv[1:]
    if len(a) != 7:
        sys.exit(__doc__.rsplit("usage: ", 1)[1])
    lst, run, res, sumsf, qd, boxt, box = a
    refuse, incomplete, diff = [], [], []
    rows = [l.split() for l in open(lst) if l.strip()]
    sums = {}
    for line in open(sumsf):
        if line.strip():
            h, n = line.rstrip("\n").split(None, 1)
            sums[n.strip().lstrip("*")] = h
    names = {}
    for line in open(boxt):
        f = line.split()
        if f and not f[0].startswith("#"):
            names[f[2]] = f[0]
    prod = {}
    for p in glob.glob(os.path.join(qd, "box*.jobs")):
        b = re.fullmatch(r"box(\d+)\.jobs", os.path.basename(p))[1]
        for line in open(p):
            f = line.split()
            if len(f) >= 3:
                prod.setdefault(os.path.basename(f[2]), []).append(names.get(b, f"box{b}?"))
    snap = {}
    sp = os.path.join(run, "SNAPSHOT.txt")
    if os.path.isfile(sp):
        txt = open(sp).read()
        for k in ("snapshot", "s1replay", "s1drv", "list"):
            m = re.search(rf"\b{k} sha256=([0-9a-f]{{64}})", txt)
            snap[k] = m[1] if m else None
        m = re.search(r"\bjobs (\d+)", txt)
        snap["jobs"] = int(m[1]) if m else None
    else:
        incomplete.append("no SNAPSHOT.txt")
    if snap:
        if snap["snapshot"] != SNAP_SUMS or snap["s1replay"] != S1REPLAY or snap["s1drv"] != S1DRV:
            refuse.append("SNAPSHOT.txt: the snapshot list, s1replay.py or s1drv.py is not the pinned one")
        if snap["list"] != sha(lst):
            refuse.append("SNAPSHOT.txt: the box's list sha256 is not this REPLAY_LIST's")
        if snap["jobs"] != len(rows):
            refuse.append(f"SNAPSHOT.txt: {snap['jobs']} jobs for {len(rows)} list lines")
    rcs = {}
    rp = os.path.join(run, "rc_jobs_replay.tsv")
    if os.path.isfile(rp):
        for line in open(rp):
            f = line.rstrip("\n").split("\t")
            if len(f) == 2:
                rcs.setdefault(f[0], []).append(f[1])
    else:
        incomplete.append("no rc_jobs_replay.tsv")
    nm = nbad = nspot = 0
    for r in rows:
        if len(r) != 6:
            refuse.append(f"list line {' '.join(r)[:80]}: not 6 fields")
            continue
        name, ck, s, kind, why, h = r
        s = int(s)
        nbad += why.startswith("bad:")
        nspot += why.startswith("spot:")
        if sums.get(ck) != h:
            refuse.append(f"{name}: SUMS entry of {ck} is not the list's sha256")
        cp = os.path.join(res, ck)
        if not os.path.isfile(cp) or sha(cp) != h:
            refuse.append(f"{name}: {ck} in RESDIR differs from the list's sha256")
            continue
        recs = [json.loads(x) for x in open(cp) if x.strip()]
        seed, tg = recs[0]["seed"], ",".join(recs[0]["targets"])
        pb = prod.get(ck, [])
        if len(pb) != 1:
            refuse.append(f"{name}: {ck} dealt {len(pb)} times in the master job files")
        elif pb[0] == box:
            refuse.append(f"{name}: {ck} was produced on {box}, the replay box")
        op = os.path.join(run, f"{name}.out")
        if not os.path.isfile(op):
            incomplete.append(f"{name}: no output")
            continue
        out = open(op).read().splitlines()
        sl = [x for x in out if re.match(r"s \d+: ", x)]
        dl = [x for x in sl if re.match(r"s \d+: DIFF", x)]
        if dl:
            diff.append(f"{name}: " + "; ".join(x[:300] for x in dl))
            continue
        summ = [x for x in out if x.startswith("replay ")]
        okm = len(sl) == 1 and re.fullmatch(rf"s {s}: MATCH \(t_pw stored \S+ s, replayed \S+ s\)", sl[0])
        oks = len(summ) == 1 and re.fullmatch(
            rf"replay \S+/{re.escape(ck)} sha256 {h[:8]} frame {kind} targets {re.escape(tg)} seed {seed}: "
            r"1 MATCH, 0 DIFF, 0 stall lines not replayed", summ[0])
        okr = rcs.get(name) == ["0"]
        if okm and oks and okr:
            nm += 1
        else:
            incomplete.append(f"{name}: " + ", ".join(w for w, ok in (("MATCH line", okm), ("summary line", oks),
                                                                       ("rc 0 once", okr)) if not ok) + " not as required")
    for name in rcs:
        if name not in {r[0] for r in rows}:
            refuse.append(f"rc file names {name}, not in the list")
    for r in rows:
        if len(r) == 6:
            print(f"  {r[0]} {r[1]} s {r[2]} {r[4]}: rc {','.join(rcs.get(r[0], ['none']))}, "
                  + ("output present" if os.path.isfile(os.path.join(run, r[0] + '.out')) else "no output"))
    if refuse:
        print("REFUSED: " + "; ".join(refuse)); sys.exit(3)
    if diff:
        print("DETERMINISM STOP: " + " | ".join(diff) + " (REG Sec. 7: no certificate is issued)"); sys.exit(1)
    if incomplete or nm != len(rows):
        print("REPLAYS INCOMPLETE: " + "; ".join(incomplete or [f"{nm} of {len(rows)} matched"])); sys.exit(2)
    print(f"REPLAYS PASS replays={nm}/{len(rows)} match={nm} diff=0 bad={nbad} spot={nspot} box={box} "
          f"snapshot={SNAP_SUMS[:8]} list={sha(lst)[:8]}")


if __name__ == "__main__":
    main()
