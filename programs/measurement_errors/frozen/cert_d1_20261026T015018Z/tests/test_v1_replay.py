"""developer 2 V1 (bitwise determinism across runs and machines) on the registered geometry.
usage: python test_v1_replay.py PREREG.json S0 NSIM OUT.json
Runs simulations S0 .. S0+NSIM-1 of the registered design with the certificate engine (certjoint.JointEngine,
class-major) and records, per simulation, the sha256 of the packed stage-1 output C0 (all 75 windows' committed
edges) and the 25 block events.  Comparing OUT files from two runs (same or different machines) is the V1 check;
the script also re-decodes the first simulation with freshly built matchings in reverse window order and records
whether C0 is identical.  Its simulations use a separate entropy (never the certificate's)."""
import sys, os, json, hashlib
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "src"))
import numpy as np
import phwin, certjoint

cfg = json.load(open(sys.argv[1]))
s0, ns, out = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
J = certjoint.JointEngine(cfg["L"], cfg["R"], cfg["p"])
P = J.P
ent = int(cfg["entropy_v1"]) if "entropy_v1" in cfg else int(cfg["entropy"]) ^ 0x5A5A5A5A5A5A5A5A
sims = list(range(s0, s0 + ns))
Ds = []
for s in sims:
    rng = np.random.default_rng(np.random.SeedSequence([ent, s]))
    Ex, Ey, Et = P.sample(rng)
    Ds.append(P.boundary(Ex, Ey, Et, P.shape))
C0s = P.stage1_batch(Ds)
rec = {}
for s, D, C0 in zip(sims, Ds, C0s):
    h = hashlib.sha256()
    for a in C0:
        h.update(np.packbits(a).tobytes())
    rng = np.random.default_rng(np.random.SeedSequence([ent, s]))
    Ex, Ey, Et = P.sample(rng)
    ev = P.events(Ex, Ey, Et, D, *C0)
    rec[str(s)] = dict(c0_sha256=h.hexdigest(), events={"%d:%d" % k: [int(v[0]), int(v[1])] for k, v in ev.items()})
# second pass on the first simulation with freshly built matchings, windows in reverse order within each class
s = sims[0]
D = Ds[0]
C0b = P.new_c0()
for key in sorted(P.classes, reverse=True):
    wshape, cl, ch, wl = P.classes[key]
    m = phwin.window_matching(wshape, cl, ch)
    for w in reversed(wl):
        P.commit(m, D, w, C0b)
    del m
same = all(np.array_equal(a, b) for a, b in zip(C0s[0], C0b))
json.dump(dict(entropy_used=ent, L=cfg["L"], R=cfg["R"], p=cfg["p"], sims=rec, second_pass_equal_first=bool(same)),
          open(out, "w"), indent=1, sort_keys=True)
print(json.dumps(dict(nsim=ns, second_pass_equal_first=bool(same))))
