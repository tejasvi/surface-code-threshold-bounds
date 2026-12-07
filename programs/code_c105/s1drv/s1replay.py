"""REDACTED_NAME, q = .105 S1 replay entry (REDACTED_LABEL; REVIEW_S_REDACTED_NAME_v2 Sec. 3 item 8): re-decodes draws of one s1drv.py chunk
file through the same joint driver and compares them with the stored records.  The chunk's q, L, R, Rm, mband, frame,
targets, seed and eng come from its records (they must agree on every record line); draw s is rebuilt from
default_rng(seed) by drawing E for s' = 0 .. s, as the driver does.  Every field except t_pw and maxrss_mb is compared:
frame_c0sha, and per target type, flag, long, nres, reach, c0sha and rmax_w, so one replayed side draw checks all its
targets.  Stall lines ("stalled": true, the scheduler's) are reported and not replayed.
Prints one line per replayed draw, "s N: MATCH" or "s N: DIFF" with each differing field (stored -> replayed), then a
summary; exit code 0 if every replayed draw matches, 1 otherwise.
usage: python -I -B s1replay.py TREE K CHUNK_FILE S_LIST [eng]     (S_LIST: comma list of s, or all)"""
import os, sys, json, hashlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import s1drv                                        # noqa: E402

KEYS = ("q", "L", "R", "Rm", "mband", "frame", "targets", "seed", "eng")
SKIP = ("t_pw", "maxrss_mb")


def compare(old, new):
    diffs = []
    for k in sorted(set(old) | set(new)):
        if k in SKIP or k == "per_target":
            continue
        if old.get(k, "<absent>") != new.get(k, "<absent>"):
            diffs.append(f"{k}: {old.get(k, '<absent>')} -> {new.get(k, '<absent>')}")
    po, pn = old.get("per_target", []), new.get("per_target", [])
    if len(po) != len(pn):
        diffs.append(f"per_target length: {len(po)} -> {len(pn)}")
    for a, b in zip(po, pn):
        t = b.get("type")
        for k in sorted(set(a) | set(b)):
            if a.get(k, "<absent>") != b.get(k, "<absent>"):
                diffs.append(f"{t}.{k}: {a.get(k, '<absent>')} -> {b.get(k, '<absent>')}")
    return diffs


def main():
    a = sys.argv[1:]
    if len(a) < 4:
        sys.exit(__doc__.rsplit("usage: ", 1)[1])
    tree, K, path, sl = a[0], int(a[1]), a[2], a[3]
    raw = open(path, "rb").read()
    lines = [json.loads(x) for x in raw.decode().splitlines() if x.strip()]
    for i, r in enumerate(lines):
        assert r["s"] == i, f"line {i} holds s = {r['s']}"
    recs = [r for r in lines if not r.get("stalled")]
    assert recs, "no record lines"
    head = {k: recs[0][k] for k in KEYS}
    for r in recs:
        assert all(r[k] == head[k] for k in KEYS), ("records disagree", {k: r[k] for k in KEYS}, head)
    eng = a[4] if len(a) > 4 else head["eng"]
    assert eng == head["eng"], (eng, head["eng"])
    want = list(range(len(lines))) if sl == "all" else sorted({int(x) for x in sl.split(",")})
    assert want and want[0] >= 0 and want[-1] < len(lines), f"s outside 0 .. {len(lines) - 1}"
    targets = s1drv.parse_targets(head["frame"], ",".join(head["targets"]))
    assert targets == head["targets"]
    s1drv.setup(tree, K, eng)
    import numpy as np
    import r2mem
    q, L, R, Rm, mband = head["q"], head["L"], head["R"], head["Rm"], head["mband"]
    J = s1drv.build(q, L, R, Rm, mband, head["frame"], targets)
    rng = np.random.default_rng(head["seed"])
    ws = set(want)
    nm = nd = nst = 0
    for s in range(want[-1] + 1):
        E = J.sample_errors(rng, q)
        if s not in ws:
            continue
        old = lines[s]
        if old.get("stalled"):
            print(f"s {s}: stall line, not replayed", flush=True)
            nst += 1
            continue
        new = s1drv.draw_record(J, E, q, L, R, Rm, mband, head["frame"], targets, head["seed"], s)
        r2mem.trim()
        diffs = compare(old, new)
        if diffs:
            nd += 1
            print(f"s {s}: DIFF " + "; ".join(diffs), flush=True)
        else:
            nm += 1
            print(f"s {s}: MATCH (t_pw stored {old['t_pw']} s, replayed {new['t_pw']} s)", flush=True)
    print(f"replay {path} sha256 {hashlib.sha256(raw).hexdigest()[:8]} frame {head['frame']} targets "
          f"{','.join(targets)} seed {head['seed']}: {nm} MATCH, {nd} DIFF, {nst} stall lines not replayed", flush=True)
    sys.exit(0 if nd == 0 else 1)


if __name__ == "__main__":
    main()
