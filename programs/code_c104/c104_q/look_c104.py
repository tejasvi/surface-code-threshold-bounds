"""Keeper-side look evaluator of the q = .104 certificate, the look program of REG_q104 Sec. 2 and 4 (pinned by sha in the
FINAL, tested by C-LOOKTEST): REDACTED_NAME's q = .103 look evaluator c103_q/look_c103.py (code_c103; REG_q103 v6 Sec. 4, 6;
REDACTED_NAME s1-s6) with one look list per type (bulk and the edge types have their own n_max, looks and c_j; the design's
"looks" maps each type to its three {j, chunks, c}) and 5-digit chunk numbers.
Reads the chunk files res_c104/c104_<type>_c<chunk:05d>.jsonl found in SRC or in its subdirectories one level down (the
keeper's runs/box*/ pulls; several copies of a chunk must agree byte for byte where both are complete), and per type
not yet decided, in seed order, with that type's own looks and c_j:
  - the complete registered-order prefix: the longest run of complete chunks 0, 1, 2, ... (a chunk is complete with
    exactly CHUNK lines, each a JSON record or stall line with this chunk's seed, s = 0 .. CHUNK-1 in order, its type, q,
    L and R; bad = flag or long is true, a stall line carries flag true);
  - walked in registered order: at each look boundary m_j inside the prefix not decided before, k = the bad count over
    chunks 0 .. m_j - 1; k <= c_j: "<type> <j> accept" (ACCEPT_<type>; its later chunks never count); k > c_3 or j = 3:
    "<type> <j> fail" (FUTILE; REDACTED_NAME B4.72 f1); otherwise "<type> <j> continue" (CONT_<type>_<j>); then, at every
    prefix length m that is not a look boundary, futility
    (Sec. 4): a bad count over chunks 0 .. m - 1 above c_3 fails the type: "<type> F<m> fail", FUTILE.
Writes, in STATEDIR: decisions.log ("<iso-utc> <type> <j> accept|continue|fail" or "<iso-utc> <type> F<m> fail", one
line per decision, appended), the decision files ACCEPT_<type>, CONT_<type>_<j>, FUTILE (atomic renames; the keeper
pushes them to every box's res_c104/looks/), and cache.json (per chunk path: size, mtime, valid, bad; never printed).
Prints the new decisions only, never a count (s2).  A malformed or conflicting chunk writes LOOK_ALERT, prints it, and
takes no decision for that type.  Exit 0, or 7 with LOOK_ALERT.
usage: look_c104.py DESIGN.json SRC STATEDIR"""
import sys, os, re, json, time

d = json.load(open(sys.argv[1]))
SRC, ST = sys.argv[2], sys.argv[3]
os.makedirs(ST, exist_ok=True)
types, ch, base, step = d["types"], int(d["chunk"]), int(d["seed_base"]), int(d["seed_step_type"])
q, L, R = float(d["q"]), int(d["L"]), int(d["R"])
LK = {t: [(int(lk["j"]), int(lk["chunks"]), int(lk["c"])) for lk in d["looks"][t]] for t in types}
for t in types:
    assert [j for j, _, _ in LK[t]] == [1, 2, 3] and LK[t][-1][1] == int(d["n_max"][t]) // ch, (t, LK[t])
    assert [m for _, m, _ in LK[t]] == sorted({m for _, m, _ in LK[t]}), (t, LK[t])
RX = re.compile(r"^c104_([A-Za-z0-9]+)_c(\d{5})\.jsonl$")
now = lambda: time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def atomic(name, text):
    p = os.path.join(ST, name)
    with open(p + ".tmp", "w") as f:
        f.write(text)
    os.replace(p + ".tmp", p)


# --- decisions so far
dec = {}                                           # type -> list of (j or "F<m>", decision)
logp = os.path.join(ST, "decisions.log")
for line in (open(logp) if os.path.exists(logp) else []):
    f = line.split()
    if len(f) == 4:
        dec.setdefault(f[1], []).append((f[2], f[3]))

# --- index of the chunk files: (type, chunk) -> paths
idx = {}
for root in [SRC] + sorted(os.path.join(SRC, e) for e in os.listdir(SRC) if os.path.isdir(os.path.join(SRC, e))):
    for e in os.listdir(root):
        m = RX.match(e)
        if m and m.group(1) in types:
            idx.setdefault((m.group(1), int(m.group(2))), []).append(os.path.join(root, e))

cache_p = os.path.join(ST, "cache.json")
cache = json.load(open(cache_p)) if os.path.exists(cache_p) else {}
alerts = []


def chunk_state(t, i, c):
    """(complete, bad count) of chunk c of type t over all its copies; complete copies must agree byte for byte"""
    best, out = None, None
    for p in idx.get((t, c), []):
        st = os.stat(p)
        key = [st.st_size, st.st_mtime_ns]
        e = cache.get(p)
        if e is None or e[:2] != key:
            raw = open(p, "rb").read()
            lines = raw.split(b"\n")[:-1] if raw.endswith(b"\n") else raw.split(b"\n")[:-1]
            ok, nb = len(lines) == ch, 0
            if ok:
                try:
                    for s, ln in enumerate(lines):
                        r = json.loads(ln)
                        if (r.get("seed") != base + step * i + c or r.get("s") != s or r.get("type") != t or
                                float(r.get("q")) != q or int(r.get("L")) != L or int(r.get("R")) != R):
                            ok = False
                            break
                        nb += 1 if (r.get("flag") is True or r.get("long") is True) else 0
                except (ValueError, TypeError):
                    ok = False
                if not ok:
                    alerts.append(f"malformed complete chunk {p}")
            e = key + [ok, nb if ok else None, None]
            cache[p] = e
        if e[2]:
            if best is None:
                best, out = p, e[3]
            elif open(best, "rb").read() != open(p, "rb").read():
                alerts.append(f"copies of {os.path.basename(p)} differ: {best} {p}")
                return False, None
    return best is not None, out


new = []
futile = os.path.exists(os.path.join(ST, "FUTILE"))
for i, t in enumerate(types):
    hist = dec.get(t, [])
    if futile or any(x[1] in ("accept", "fail") for x in hist):
        continue
    done_looks = {int(x[0]) for x in hist if x[1] == "continue"}
    looks = LK[t]
    c3 = looks[-1][2]
    nalert = len(alerts)
    prefix, cum = 0, []                            # cum[c] = bad count over chunks 0 .. c
    nc = looks[-1][1]
    while prefix < nc:
        ok, nb = chunk_state(t, i, prefix)
        if not ok:
            break
        cum.append((cum[-1] if cum else 0) + nb)
        prefix += 1
    if len(alerts) > nalert:
        continue                                   # no decision for a type with a malformed or conflicting chunk
    # walk the prefix in registered order: each look is decided at its boundary (an accepted type's later chunks never
    # [internal process detail]
    for p in range(1, prefix + 1):
        k = cum[p - 1]
        lk = next(((j, cj) for j, m, cj in looks if m == p), None)
        if lk and lk[0] not in done_looks:
            j, cj = lk
            if k <= cj:
                new.append((t, str(j), "accept"))
                break
            if j == 3 or k > c3:                   # no later look can accept: fail at this look (REDACTED_NAME B4.72 f1)
                new.append((t, str(j), "fail"))
                futile = True
                break
            new.append((t, str(j), "continue"))
            done_looks.add(j)
        if k > c3:
            new.append((t, f"F{p}", "fail"))
            futile = True
            break
    if futile:
        break

with open(cache_p + ".tmp", "w") as f:
    json.dump(cache, f)
os.replace(cache_p + ".tmp", cache_p)
with open(logp, "a") as f:
    for t, j, x in new:
        f.write(f"{now()} {t} {j} {x}\n")
for t, j, x in new:
    if x == "accept":
        atomic(f"ACCEPT_{t}", f"{now()} {t} accepted at look {j}\n")
    elif x == "continue":
        atomic(f"CONT_{t}_{j}", f"{now()} {t} look {j}: continue\n")
    else:
        atomic("FUTILE", f"{now()} {t} {j}: fail (futility: the certificate ends)\n")
    print(f"look: {t} {'look ' + j if j[0] != 'F' else 'prefix ' + j[1:] + ' chunks'}: {x}", flush=True)
if alerts:
    atomic("LOOK_ALERT", "".join(f"{now()} {a}\n" for a in alerts))
    for a in alerts:
        print(f"LOOK ALERT: {a}", flush=True)
    sys.exit(7)
