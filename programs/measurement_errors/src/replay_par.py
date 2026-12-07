"""developer 2 D1: parallel replay of the bad simulations (the same check as replay_bad.py, which stays the reference).
usage: python replay_par.py [--part I/N] PREREG.json W OUT1.jsonl [OUT2.jsonl ...]
Every simulation listed as bad in the given output files is re-simulated (same entropy and index; simulation s uses
SeedSequence([entropy, s]), so the batching does not matter) with the registered engine in W worker processes; all 25
events must match the record of that chunk (bad types listed, all other types good).  --part I/N replays only every
N-th bad simulation starting at I (sorted order), to keep one-core runs short.  Pass only files produced on other
machines.  Prints MISMATCH lines and one summary line; exits 1 on any mismatch or missing replay."""
import sys, os, json, time
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import multiprocessing as mp
import certjoint


def work(args):
    cfg, sims = args
    J = certjoint.JointEngine(cfg["L"], cfg["R"], cfg["p"])
    out = []
    for i in range(0, len(sims), 8):
        for s, ev in J.run_batch(int(cfg["entropy"]), sims[i:i + 8]):
            out.append((int(s), {"%d:%d" % k: (int(v[0]), int(v[1])) for k, v in ev.items() if v[0] or v[1]}))
    return out


if __name__ == "__main__":
    argv = sys.argv[1:]
    PI, PN = 0, 1
    if argv[0] == "--part":
        PI, PN = (int(x) for x in argv[1].split("/"))
        assert 0 <= PI < PN, "bad --part"
        argv = argv[2:]
    cfg = json.load(open(argv[0]))
    W = int(argv[1])
    bad = {}
    for fn in argv[2:]:
        for line in open(fn):
            try:
                r = json.loads(line)
            except Exception:
                continue
            for s, t, f, lg in r["bad"]:
                bad.setdefault(int(s), {})[t] = (int(f), int(lg))
    total = len(bad)
    sims = sorted(bad)[PI::PN]
    parts = [sims[k::W] for k in range(W) if sims[k::W]]
    t0 = time.time()
    res = []
    if parts:
        with mp.get_context("fork").Pool(len(parts)) as pool:
            res = pool.map(work, [(cfg, part) for part in parts], chunksize=1)
    mism = 0
    done = set()
    for out in res:
        for s, mine in out:
            done.add(s)
            if mine != bad[s]:
                mism += 1
                print("MISMATCH sim", s, "record", bad[s], "replay", mine)
    ok = mism == 0 and done == set(sims)
    print(json.dumps(dict(bad_simulations=total, part="%d/%d" % (PI, PN), in_part=len(sims), replayed=len(done),
                          mismatches=mism, workers=len(parts),
                          wall_s=round(time.time() - t0, 1), verdict="PASS" if ok else "FAIL")))
    sys.exit(0 if ok else 1)
