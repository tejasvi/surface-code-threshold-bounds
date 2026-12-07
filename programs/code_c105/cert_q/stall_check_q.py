"""Check of the stall gate (cert_q/stall_gate_q.sh; REDACTED_NAME, 30 Oct): reads DIR/st_<eng>_<k>.txt (stdout of
cert_q/v4_one_q.py under timeout -s USR1 CAP; its faulthandler stack dump at the cap) for ENG c and r2 and samples k = 0 .. N-1 and writes
DIR/STALL_GATE.txt.  A job is done iff its result line is present; otherwise it timed out, and its stall is classified
from the current thread's stack (innermost frame first): the innermost frame outside the Python library (site- or
dist-packages, the standard library) decides: a stage-1 window solve ("stage1": code_r2's engine nd_kw_cskew3r.py,
nd_kw_skew.py, pmp.py; post3.py, post3r.py, post_s3.py, post_window.py, dual_rect.py, nd_kw_c.py, nd_kw_fast.py,
fastbuild.py, wdcore.py, wdcore_r.py, and fullcode_pw_r.py's S3' stage 1) or anything else ("later": fullcode.py's levels
and top stage, the wrapper).  Decision (REDACTED_NAME): a code_r2 stage-1 stall on a sample that does not also
time out under nd_kw_c -> "code_r2 allowed: no" (ENGINE_SELECTED = nd_kw_c); a stall in later stages or under both
engines -> recorded as a tool issue, "code_r2 allowed: yes".
usage: stall_check_q.py DIR L R SEED CAP N  |  stall_check_q.py --selftest"""
import sys, os, re

STAGE1 = ("nd_kw_cskew3r.py", "nd_kw_skew.py", "pmp.py", "post3.py", "post3r.py", "post_s3.py", "post_window.py",
          "dual_rect.py", "nd_kw_c.py", "nd_kw_fast.py", "fastbuild.py", "wdcore.py", "wdcore_r.py", "fullcode_pw_r.py")


def classify(text):
    """'done', 'stage1' or 'later' for one job's output"""
    if re.search(r"^V4 one sample eng ", text, re.M):
        return "done"
    cur = text.split("Current thread", 1)[-1] if "Current thread" in text else text
    files = [f for f in re.findall(r'File "([^"]+)", line \d+', cur)
             if "-packages/" not in f and not re.search(r"/lib/python3\.\d+/", f)]
    return "stage1" if files and os.path.basename(files[0]) in STAGE1 else "later"


def decide(res):
    """res[(eng, k)] -> (line, allowed)"""
    n = len({k for _, k in res})
    done = {e: sum(res[(e, k)] == "done" for k in range(n)) for e in ("r2", "c")}
    s1 = [k for k in range(n) if res[("r2", k)] == "stage1" and res[("c", k)] == "done"]
    tool = [k for k in range(n) if res[("r2", k)] != "done" and k not in s1]
    allowed = not s1
    line = (f"code_r2 {done['r2']}/{n} done, nd_kw_c {done['c']}/{n} done; code_r2 stage-1 stalls {s1}; tool issues "
            f"(later stage or both engines) {tool}; code_r2 allowed: {'yes' if allowed else 'no'}")
    return line, allowed


if sys.argv[1] == "--selftest":
    s1 = 'Current thread 0x1 (most recent call first):\n  File "/x/nd_kw_cskew3r.py", line 9 in nd_marginals\n  File "/x/fullcode_pw_r.py", line 99 in decode_pw\n'
    lt = 'Current thread 0x1 (most recent call first):\n  File "/x/fullcode.py", line 9 in decode\n  File "/x/v4_one_q.py", line 40 in <module>\n'
    ok = "V4 one sample eng r2 q=0.102 L=8 R=11 8x8 seed 1 sample 0: block-event mismatches 0 of 16; invalid 0; total 1.0 s\n"
    pm1 = 'Current thread 0x1 (most recent call first):\n  File "/v/lib/python3.12/site-packages/pymatching/matching.py", line 5 in decode\n  File "/x/fullcode_pw_r.py", line 120 in decode_pw\n'
    pm2 = 'Current thread 0x1 (most recent call first):\n  File "/v/lib/python3.12/site-packages/pymatching/matching.py", line 5 in decode\n  File "/x/fullcode.py", line 77 in decode\n  File "/x/fullcode_pw_r.py", line 130 in decode_pw\n'
    assert classify(ok) == "done" and classify(s1) == "stage1" and classify(lt) == "later"
    assert classify(pm1) == "stage1" and classify(pm2) == "later"
    cases = [({("r2", 0): "done", ("c", 0): "done"}, True), ({("r2", 0): "stage1", ("c", 0): "done"}, False),
             ({("r2", 0): "stage1", ("c", 0): "stage1"}, True), ({("r2", 0): "later", ("c", 0): "done"}, True)]
    for res, want in cases:
        assert decide(res)[1] == want, (res, decide(res))
    print("stall_check selftest PASS (classify: done / stage1 / later, library frames skipped; decide: 4 cases)")
    sys.exit(0)
d, L, R, seed, cap, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
res = {}
for e in ("r2", "c"):
    for k in range(n):
        p = f"{d}/st_{e}_{k}.txt"
        res[(e, k)] = classify(open(p, errors="replace").read()) if os.path.exists(p) else "later"
line, allowed = decide(res)
full = f"stall gate V4 q=0.102 L={L} R={R} seed {seed} cap {cap}s: " + line
with open(f"{d}/STALL_GATE.txt", "w") as f:
    f.write("".join(f"{e} sample {k}: {res[(e, k)]}\n" for e in ("r2", "c") for k in range(n)) + full + "\n")
print(full)
sys.exit(0)
