"""D2: independent cross-check of tmgen's state graph with the Python rules of tm_bulk2.py (RULES = MJSP).
usage: python xcheck_graph.py PREFIX M SHARD NSHARDS
For every state i with i % NSHARDS == SHARD (in PREFIX.states order):
  (a) the state is legal: K+1 distinct vertices, non-backtracking, no sub-window of 2..K edges excluded;
  (b) its legal successors (Python) are exactly tmgen's transitions from i (same next state, same label).
And (c) completeness: a Python DFS over the first two steps assigned to this shard (first-two-step index % NSHARDS
== SHARD) enumerates all legal states and checks each one is in PREFIX.states.
Prints one JSON line with counts; VERDICT PASS iff no mismatch."""
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import json, itertools
import numpy as np
import tm_bulk2 as T

T.RULES = "MJSP"
pre, M, shard, nsh = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
K = M - 1
names = [l.split() for l in open(pre + ".states")]
keys = [(tuple(int(ch) for ch in a), tuple(b)) for a, b in names]
index = {k: i for i, k in enumerate(keys)}
dt = np.dtype([("a", "<i4"), ("b", "<i4"), ("e", "u1")])
tr = np.fromfile(pre + ".trans", dtype=dt)
mine = (tr["a"] % nsh) == shard
trm = tr[mine]
order = np.argsort(trm["a"], kind="stable")
trm = trm[order]
starts = np.searchsorted(trm["a"], np.arange(len(keys)))
ends = np.searchsorted(trm["a"], np.arange(len(keys)), side="right")


def pts_of(steps):
    p = [np.zeros(3, int)]
    for s in steps:
        p.append(p[-1] + T.DIRS[s])
    return p


def legal(steps, labs):
    if any(steps[i + 1] == T.NEG[steps[i]] for i in range(len(steps) - 1)):
        return False
    p = pts_of(steps)
    if len({tuple(x) for x in p}) < len(p):
        return False
    for j in range(2, len(steps) + 1):
        for i0 in range(0, len(steps) - j + 1):
            if T.window_excluded(list(steps[i0:i0 + j]), list(labs[i0:i0 + j])):
                return False
    return True


bad_legal = bad_succ = 0
nst = 0
for i in range(shard, len(keys), nsh):
    steps, labs = keys[i]
    nst += 1
    if not legal(steps, labs):
        bad_legal += 1
        continue
    p = pts_of(steps)
    mysucc = set()
    for s4 in range(6):
        if s4 == T.NEG[steps[-1]]:
            continue
        v4 = p[-1] + T.DIRS[s4]
        if any((v4 == q).all() for q in p):
            continue
        for l4 in "EC":
            st2 = list(steps) + [s4]
            lb2 = list(labs) + [l4]
            if any(T.window_excluded(st2[-j:], lb2[-j:]) for j in range(2, M + 1)):
                continue
            nxt = (tuple(st2[1:]), tuple(lb2[1:]))
            if nxt not in index:
                mysucc.add((-1, l4 == "E"))
            else:
                mysucc.add((index[nxt], l4 == "E"))
    cs = set((int(b), bool(e)) for b, e in zip(trm["b"][starts[i]:ends[i]], trm["e"][starts[i]:ends[i]]))
    if cs != mysucc:
        bad_succ += 1

# (c) completeness by Python DFS, shard by the first two steps
missing = 0
found = 0
first2 = [(a, b) for a in range(6) for b in range(6) if b != T.NEG[a]]


def dfs(steps, labs):
    global missing, found
    if len(steps) == K:
        found += 1
        if (tuple(steps), tuple(labs)) not in index:
            missing += 1
        return
    p = pts_of(steps)
    for s in range(6):
        if steps and s == T.NEG[steps[-1]]:
            continue
        v = p[-1] + T.DIRS[s]
        if any((v == q).all() for q in p):
            continue
        for l in "EC":
            st2, lb2 = steps + [s], labs + [l]
            if any(T.window_excluded(st2[-j:], lb2[-j:]) for j in range(2, len(st2) + 1)):
                continue
            dfs(st2, lb2)


for k, (a, b) in enumerate(first2):
    if k % nsh != shard:
        continue
    for la in "EC":
        for lb in "EC":
            if T.window_excluded([a, b], [la, lb]):
                continue
            dfs([a, b], [la, lb])
print(json.dumps(dict(prefix=pre, M=M, shard=shard, nshards=nsh, states_checked=nst, illegal=bad_legal,
                      successor_mismatch=bad_succ, dfs_found=found, dfs_missing=missing,
                      verdict="PASS" if (bad_legal == 0 and bad_succ == 0 and missing == 0) else "FAIL")), flush=True)
