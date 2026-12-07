"""developer 2 D1 certificate driver (joint 25-type design, class-major engine certjoint.JointEngine).
usage: python certify.py PREREG.json OUT.jsonl WORKERS [SHARD NSHARDS]
- Chunks j = 0 .. N/batch - 1; chunk j = simulations [j*batch, (j+1)*batch); simulation s uses numpy
  default_rng(SeedSequence([entropy, s])).  A shard runs the chunks with j % NSHARDS == SHARD.
- One JSON line per finished chunk, appended and flushed: j, sims, per-type counts [flagged, long, bad], the list of
  bad simulations (s, type, flagged, long), wall seconds, host, pid.  Chunks already present in OUT are skipped
  (resume after a crash or preemption; a line cut by a crash fails to parse and its chunk is redone).
- Nothing in this driver depends on the results (no early stopping)."""
import sys, os
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import json, time, socket
import multiprocessing as mp

_E = {}


def work(arg):
    import certjoint
    cfg, j = arg
    if "E" not in _E:
        _E["E"] = certjoint.JointEngine(cfg["L"], cfg["R"], cfg["p"])
    E = _E["E"]
    b = cfg["batch"]
    sims = list(range(j * b, (j + 1) * b))
    t0 = time.time()
    res = E.run_batch(int(cfg["entropy"]), sims)
    cnt = {}
    bad = []
    for s, ev in res:
        for (bt, bx), (f, lg) in ev.items():
            k = "%d:%d" % (bt, bx)
            c = cnt.setdefault(k, [0, 0, 0])
            c[0] += int(f)
            c[1] += int(lg)
            c[2] += int(f or lg)
            if f or lg:
                bad.append([s, k, int(f), int(lg)])
    return dict(j=j, sims=[sims[0], sims[-1] + 1], counts=cnt, bad=bad, wall=round(time.time() - t0, 2),
                host=socket.gethostname(), pid=os.getpid())


def main():
    cfg = json.load(open(sys.argv[1]))
    out = sys.argv[2]
    W = int(sys.argv[3])
    shard, nsh = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (0, 1)
    N, b = int(cfg["N"]), int(cfg["batch"])
    assert N % b == 0
    done = set()
    if os.path.exists(out):
        for line in open(out):
            try:
                done.add(json.loads(line)["j"])
            except Exception:
                pass
    items = [(cfg, j) for j in range(N // b) if j % nsh == shard and j not in done]
    print(json.dumps(dict(start=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), items=len(items), workers=W,
                          shard=shard, nshards=nsh, host=socket.gethostname())), flush=True)
    ctx = mp.get_context("fork")
    with ctx.Pool(W) as pool, open(out, "a") as f:
        for r in pool.imap_unordered(work, items, chunksize=1):
            f.write(json.dumps(r) + "\n")
            f.flush()


if __name__ == "__main__":
    main()
