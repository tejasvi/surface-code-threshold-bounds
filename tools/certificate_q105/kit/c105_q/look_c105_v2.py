#!/usr/bin/env python3
"""look_c105_v2.py = look_c105.py (REDACTED_SHA) with the bulk in dealing order (REDACTED_NAME's RULING_q105_rehome_bulkorder_REDACTED_NAME_v1
REDACTED_SHA, m5 rule (b); REDACTED_NAME desk, written by successor REDACTED_NAME): the bulk-carrying chunks in the order of their lines in the
append-only dealing ledger QUEUE_DIR/assigned.txt ("<job index> <box>", written by assign_c105.py: ticks in time order,
within a tick box by box in the keeper's box order, list order within a box), then s; edge orders unchanged (chunk order).
Before any look, the ledger and the master job files must agree: every ledger job index once, each box's job file holding
exactly that box's ledger jobs in ledger order (else an assert: exit 1, no decision, eligible.json unchanged).
q = .105 certificate look program for S1 side frames with S2-lite (a) (REDACTED_NAME, keeper side, one call per keeper tick on
main). Run after the pull and before the fleet queue (assign_c105.py) in every tick.
- Registered orders (REG_q105's S1 item 2, as the kit deals them):
  - an edge type of side S: the side's chunks that were dealt with the type among their targets, in chunk order, then
    s = 0..CHUNK-1 within a chunk (a side's three edge types share the draws);
  - bulk: the chunks of any kind dealt with bulk among their targets, in ledger order (queue/assigned.txt), then s.
  The dealt targets are read from the master job files (queue/box<B>.jobs); every record also carries them.
- Looks per type at the FINAL's sizes (looks[type] = [{j, n, chunks, c}, ...]), on complete registered-order prefixes:
  "accept" when the prefix of look j is complete and its bad count is <= c_j; "continue" (j < 3) or "fail" (j = 3) when
  it is complete and the count is larger; S2-lite (a): "continue" (or "fail" past c_3) as soon as the count over the
  completed part of the prefix exceeds c_j, since counts only grow. A record is bad for a type when its per_target entry
  for that type has flag or long, or the record is a stall line (bad for every open target).
- Decisions are appended to state/looks/decisions.log as "<UTC> <type> <look> <accept|continue|fail> count <k> of <n>
  (complete|curtailed)"; the state is rebuilt from that log at every call, so a call never repeats a decision.
- queue/eligible.json (atomic): mode frames; sides L and R with their open edge types and limit = the smallest pending
  look boundary in chunks over their open types; bulk open and limit_samples = its pending look's n. On "fail" the file
  closes every type and state/looks/FAIL is written: the keeper stops the fleet.
- It reads no record outside a type's prefix and no file in a sealed folder.
usage: look_c105_v2.py FINAL_JSON JOBS_ALL QUEUE_DIR RUNS_DIR LOOKS_DIR"""
import glob, json, os, re, sys, time

fin, ja, qd, runs, ld = sys.argv[1:6]
F = json.load(open(fin))
TYPES = F["types"]
SIDE = {"L": ["L0", "L1", "L2"], "R": ["R0", "R1", "R2"]}
CH = int(F["chunk"])
LOOKS = {t: [(int(x["n"]), int(x["chunks"]), int(x["c"])) for x in F["looks"][t]] for t in TYPES}
os.makedirs(ld, exist_ok=True)
dlog = os.path.join(ld, "decisions.log")
now = lambda: time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())  # noqa: E731

# list order and dealt targets
pos = {}
for i, line in enumerate(open(ja)):
    t = line.split()
    if t:
        pos[os.path.basename(t[2])] = (i, t[11], int(t[2].rsplit("_c", 1)[1][:-6]))
dealt, boxf = {}, {}
for p in glob.glob(os.path.join(qd, "box*.jobs")):
    m = re.fullmatch(r"box(\d+)\.jobs", os.path.basename(p))
    assert m, ("master job file name", p)
    for line in open(p):
        t = line.split()
        if t:
            f = os.path.basename(t[2])
            assert f not in dealt, ("dealt twice", f)
            dealt[f] = t[12].split(",")
            boxf.setdefault(m[1], []).append(f)
# the dealing ledger: ledger position of every dealt chunk; it must agree with the master job files box by box
idxf = {i: f for f, (i, _, _) in pos.items()}
lpos, ledbox = {}, {}
led = os.path.join(qd, "assigned.txt")
if os.path.exists(led):
    for n, line in enumerate(open(led)):
        a, b = line.split()
        f = idxf[int(a)]
        assert f not in lpos, ("ledger: job twice", a)
        lpos[f] = n
        ledbox.setdefault(b, []).append(f)
assert ledbox == boxf, "the ledger and the master job files disagree"
order = {t: [] for t in TYPES}
for f in sorted(dealt, key=lambda x: pos[x][0]):
    i, kind, c = pos[f]
    for t in dealt[f]:
        if t != "bulk":
            order[t].append(f)
order["bulk"] = sorted((f for f in dealt if "bulk" in dealt[f]), key=lambda x: lpos[x])
for s, ts in SIDE.items():
    for t in ts:
        cs = [pos[f][2] for f in order[t]]
        assert cs == sorted(cs) and all(pos[f][1] == s for f in order[t]), ("edge order", t)
# chunk files: the copy with the most complete lines over the box copies; never a sealed folder
best = {}
for p in glob.glob(os.path.join(runs, "box*", "res_c105", "*.jsonl")):
    n = open(p, "rb").read().count(b"\n")
    b = os.path.basename(p)
    if b not in best or n > best[b][0]:
        best[b] = (n, p)


def bad_in(f, t):
    """bad count of type t in chunk file f; None if the chunk is not complete"""
    if f not in best or best[f][0] < CH:
        return None
    k = 0
    with open(best[f][1]) as g:
        for line in g.read().split("\n")[:CH]:
            r = json.loads(line)
            if r.get("stalled"):
                k += 1
                continue
            e = [x for x in r["per_target"] if x["type"] == t]
            assert len(e) == 1, ("type not in the record", f, t)
            k += int(bool(e[0]["flag"]) or bool(e[0]["long"]))
    return k


# state from the log
state = {t: "open" for t in TYPES}
look = {t: 0 for t in TYPES}                                   # index of the pending look
if os.path.exists(dlog):
    for line in open(dlog):
        p = line.split()
        if len(p) >= 4:
            t, j, d = p[1], int(p[2]), p[3]
            assert j == look[t] + 1 and state[t] == "open", ("decision log out of order", line)
            if d == "accept":
                state[t] = "accepted"
            elif d == "fail":
                state[t] = "failed"
            else:
                look[t] += 1
new = []
changed = True
while changed:
    changed = False
    for t in TYPES:
        if state[t] != "open":
            continue
        n, nch, c = LOOKS[t][look[t]]
        c3 = LOOKS[t][-1][2]
        pre = order[t][:nch]
        ks = [bad_in(f, t) for f in pre]
        done = [k for k in ks if k is not None]
        k = sum(done)
        complete = len(pre) == nch and len(done) == nch
        d = None
        if complete:
            d = "accept" if k <= c else ("continue" if look[t] < 2 else "fail")
            how = "complete"
        elif k > c:
            d = "continue" if (look[t] < 2 and k <= c3) else "fail"
            how = "curtailed"
        if d:
            new.append(f"{now()} {t} {look[t] + 1} {d} count {k} of {n} ({how})")
            if d == "accept":
                state[t] = "accepted"
            elif d == "fail":
                state[t] = "failed"
            else:
                look[t] += 1
                changed = True
with open(dlog, "a") as g:
    for line in new:
        g.write(line + "\n")
        print("DECISION " + line)
failed = any(state[t] == "failed" for t in TYPES)
if failed:
    open(os.path.join(ld, "FAIL"), "a").write(now() + "\n")
E = {"mode": "frames", "sides": {}, "bulk": {}}
for s, ts in SIDE.items():
    op = [t for t in ts if state[t] == "open" and not failed]
    E["sides"][s] = {"open": op, "limit": min((LOOKS[t][look[t]][1] for t in op), default=0)}
E["bulk"] = {"open": state["bulk"] == "open" and not failed, "limit_samples": LOOKS["bulk"][look["bulk"]][0]}
tmp = os.path.join(qd, "eligible.json.tmp")
with open(tmp, "w") as g:
    json.dump(E, g)
os.replace(tmp, os.path.join(qd, "eligible.json"))
print("STATE " + " ".join(f"{t}:{state[t]}@{look[t] + 1}" for t in TYPES) + (" FAIL" if failed else ""))
