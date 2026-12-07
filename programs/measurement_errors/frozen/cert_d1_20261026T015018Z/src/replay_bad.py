"""developer 2: replay the bad simulations of certificate output files on this machine and compare the 25 block events.
usage: python replay_bad.py PREREG.json OUT1.jsonl [OUT2.jsonl ...]
Every simulation listed as bad in some chunk record is re-simulated (same entropy and index) with the registered
engine; all 25 events must match the record of that chunk (bad types listed, all other types good)."""
import sys, os, json
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import certjoint

cfg = json.load(open(sys.argv[1]))
bad = {}
for fn in sys.argv[2:]:
    for line in open(fn):
        try:
            r = json.loads(line)
        except Exception:
            continue
        for s, t, f, lg in r["bad"]:
            bad.setdefault(int(s), {})[t] = (int(f), int(lg))
J = certjoint.JointEngine(cfg["L"], cfg["R"], cfg["p"])
sims = sorted(bad)
mism = 0
for i in range(0, len(sims), 8):
    for s, ev in J.run_batch(int(cfg["entropy"]), sims[i:i + 8]):
        mine = {"%d:%d" % k: (int(v[0]), int(v[1])) for k, v in ev.items() if v[0] or v[1]}
        if mine != bad[s]:
            mism += 1
            print("MISMATCH sim", s, "record", bad[s], "replay", mine)
print(json.dumps(dict(bad_simulations=len(sims), mismatches=mism, verdict="PASS" if mism == 0 else "FAIL")))
