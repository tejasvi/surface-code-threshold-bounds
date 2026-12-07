#!/usr/bin/env python3
"""q = .105 kit, keeper side of the fleet queue (REDACTED_NAME, REDACTED_LABEL S2-lite (c)). One call per keeper tick, on the host00.
It reads the registered launch-ordered job list, the queue state, and each box's pulled res_c105/status.json. It then:
- appends the next eligible jobs, in launch order and first fit, to the master job file of each box with room. Room is
  running + buffered jobs < NW + BUF and their MemoryMax + the job's <= CAP + BUF x max MemoryMax. Buffered jobs are
  assigned but not started; the box's own scheduler enforces NW and CAP;
- closes a box's queue (box<B>.closed, pushed as res_c105/QUEUE_CLOSED) once no unassigned job is left, or none can ever
  become eligible (eligible.json says every type is decided);
- lists the boxes that may be released: queue closed, a fresh status with nothing running or pending, or the scheduler's
  final status.
A job is assigned to one box only, once, and never moves. The record set is defined by the job list and its seeds, not by
the boxes.
Eligibility: without state/queue/eligible.json every job is eligible (the characterization). With it, a job of kind K
and chunk c is eligible while the key K is open and c < limit[K]. The look program writes eligible.json from posted
decisions (hold-back). In frames mode (eligible.json "mode": "frames", the certificate with S1 side frames), lines are
dealt in list order: a line that is not eligible is skipped, an eligible one is never skipped for room (the tick stops);
a side line's targets are its side's open edge types (chunk below the side's limit) plus bulk when the bulk is open and
the line's bulk samples stay within the bulk's limit; a bulk-only line needs the same bulk condition. The dealt targets
replace the registered full list in the dealt line, so the bulk order (bulk-carrying lines in list order) is fixed at
dealing from posted decisions only.
usage: assign_c105.py JOBS_ALL QUEUE_DIR RUNS_DIR NW CAP_GB BUF STALE_S BOX... (box ids; the keeper passes the RUNNING
boxes)
Prints one ASSIGN line per box that got jobs, CLOSE lines, RELEASE lines and a summary; exit 0."""
import json, os, re, sys, time
from datetime import datetime, timezone

jobs_all, qd, runs = sys.argv[1], sys.argv[2], sys.argv[3]
NW, CAP, BUF, STALE = int(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6]), float(sys.argv[7])
BOXES = sys.argv[8:]
assert BOXES and all(re.fullmatch(r"\d+", b) for b in BOXES), BOXES
os.makedirs(qd, exist_ok=True)


def key_chunk(out):
    """(kind key, chunk) from a chunk file name: <prefix>_<key>_c<chunk>.jsonl"""
    m = re.search(r"_([A-Za-z0-9]+)_c(\d+)\.jsonl$", out)
    return m[1], int(m[2])


ALL = []
for i, line in enumerate(open(jobs_all)):
    t = line.split()
    if t:
        k, c = key_chunk(t[2])
        ALL.append(dict(i=i, line=line if line.endswith("\n") else line + "\n", mem=float(t[0]), key=k, chunk=c))
maxmem = max(j["mem"] for j in ALL)
led = os.path.join(qd, "assigned.txt")                         # "<job index> <box>" per line, append-only
assigned, order = {}, {}                                       # order[b][k] = global index of line k of box b's file
if os.path.exists(led):
    for line in open(led):
        a, b = line.split()
        assert int(a) not in assigned, f"job {a} assigned twice"
        assigned[int(a)] = b
        order.setdefault(b, []).append(int(a))
el = os.path.join(qd, "eligible.json")
E = json.load(open(el)) if os.path.exists(el) else None
FR = E is not None and E.get("mode") == "frames"
ORDERF = {"L": ["L0", "L1", "L2", "bulk"], "R": ["R0", "R1", "R2", "bulk"], "bulk": ["bulk"]}


def dealt_bulk_samples():
    """bulk samples already dealt: every dealt side-frame or bulk-only line whose targets hold bulk (master job files)"""
    n = 0
    for fn in os.listdir(qd):
        if fn.startswith("box") and fn.endswith(".jobs"):
            for line in open(os.path.join(qd, fn)):
                t = line.split()
                if len(t) > 12 and t[3] == "s1drv/s1drv.py" and "bulk" in t[12].split(","):
                    n += int(t[1])
    return n


def frame_targets(j, bulk_pos):
    """frames mode: the targets this line would be dealt with now ([] = not eligible). Side line: the side's open edge
    types if its chunk is below the side's limit, plus bulk if the bulk is open and the line's bulk samples stay within
    the bulk's limit; bulk-only line: bulk under the same condition."""
    t = j["line"].split()
    kind, ns = t[11], int(t[1])
    bk = E["bulk"]
    bulk_ok = bool(bk["open"]) and bulk_pos + ns <= int(bk["limit_samples"])
    if kind == "bulk":
        return ["bulk"] if bulk_ok else []
    side = E["sides"][kind]
    if not side["open"] or j["chunk"] >= int(side["limit"]):
        return []
    return [x for x in ORDERF[kind] if x in side["open"] and x != "bulk"] + (["bulk"] if bulk_ok else [])


def eligible(j):
    if E is None:
        return True
    if FR:
        return bool(frame_targets(j, BULK_POS[0]))
    st = E.get(j["key"])
    return bool(st) and st["open"] and j["chunk"] < st["limit"]


def never_more():
    """True when no unassigned job can become eligible later"""
    if E is None:
        return True
    if FR:
        return not any(E["sides"][s]["open"] for s in E["sides"]) and not E["bulk"]["open"]
    return all(not E.get(j["key"], {}).get("open", False) for j in ALL if j["i"] not in assigned)


BULK_POS = [dealt_bulk_samples() if FR else 0]


def age_s(ts):
    return time.time() - datetime.strptime(ts, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc).timestamp()


st = {}
for b in BOXES:
    p = os.path.join(runs, f"box{b}", "res_c105", "status.json")
    try:
        s = json.load(open(p))
        st[b] = s if age_s(s["t"]) <= STALE else None
    except (FileNotFoundError, json.JSONDecodeError, KeyError):
        st[b] = None
byidx = {j["i"]: j for j in ALL}
load = {}
for b in BOXES:
    mine = [i for i, bb in assigned.items() if bb == b]
    s = st[b]
    if s is None:
        load[b] = None                                         # no fresh status: assign nothing to it this tick
        continue
    ob = order.get(b, [])                                       # the box's job indices are its file's line numbers
    run = {ob[r[0]] for r in s["running"]}
    done = {ob[k] for k in s["done"]}
    buf = [i for i in mine if i not in run and i not in done]
    load[b] = dict(n=len(run) + len(buf), mem=sum(r[2] for r in s["running"]) + sum(byidx[i]["mem"] for i in buf))
newly = {b: [] for b in BOXES}
for j in ALL:
    if j["i"] in assigned or not eligible(j):
        continue
    cands = [b for b in BOXES if load[b] is not None and load[b]["n"] < NW + BUF
             and load[b]["mem"] + j["mem"] <= CAP + BUF * maxmem and not os.path.exists(os.path.join(qd, f"box{b}.closed"))]
    if not cands:
        if FR:
            break                                              # frames: an eligible line is never skipped for room
        continue                                               # first fit: a later, smaller job may still fit
    b = min(cands, key=lambda x: (load[x]["n"], int(x)))
    if FR:
        tg = frame_targets(j, BULK_POS[0])
        t = j["line"].split()
        t[12] = ",".join(tg)                                  # the dealt targets, fixed now from posted decisions
        j = dict(j, line=" ".join(t) + "\n")
        if "bulk" in tg:
            BULK_POS[0] += int(t[1])
    assigned[j["i"]] = b
    newly[b].append(j)
    load[b]["n"] += 1
    load[b]["mem"] += j["mem"]
with open(led, "a") as f:
    for b in BOXES:
        for j in newly[b]:
            f.write(f"{j['i']} {b}\n")
for b in BOXES:
    if newly[b]:
        with open(os.path.join(qd, f"box{b}.jobs"), "a") as f:
            for j in newly[b]:
                f.write(j["line"])
        print(f"ASSIGN box{b} {len(newly[b])} jobs: {newly[b][0]['i']}..{newly[b][-1]['i']}")
left = [j for j in ALL if j["i"] not in assigned]
if not any(eligible(j) for j in left) and never_more():
    for b in BOXES:
        cf = os.path.join(qd, f"box{b}.closed")
        nmine = sum(1 for bb in assigned.values() if bb == b)
        # close only once the box's scheduler has read every line assigned to it (its fresh status says so)
        if not os.path.exists(cf) and st[b] is not None and st[b]["jobs"] == nmine:
            with open(cf, "w") as f:
                f.write(time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()) + "\n")
            print(f"CLOSE box{b}")
for b in BOXES:
    s = st[b]
    if os.path.exists(os.path.join(qd, f"box{b}.closed")) and s is not None and s.get("closed") and \
            (s.get("final") or (not s["running"] and not s["pending"])):
        print(f"RELEASE box{b}")
print(f"queue: {len(ALL)} jobs, {len(assigned)} assigned, {len(left)} unassigned "
      f"({sum(1 for j in left if eligible(j))} eligible); boxes with a fresh status {sum(1 for b in BOXES if st[b])}/{len(BOXES)}")
