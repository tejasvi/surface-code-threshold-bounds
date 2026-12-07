"""developer 2: write the D1 certificate pre-registration JSON (status DRAFT until frozen).
usage: python make_prereg_d1.py OUT.json p L R D a0 a1 eps_star N batch kmax ENTROPY|new
The entropy is drawn from os.urandom at creation when 'new' is given; it is printed and stored, and never reused.
Code hashes are read from the files at creation time; the frozen code snapshot must match them."""
import sys, os, json, hashlib, time

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(here)
out = sys.argv[1]
p, L, R, D, a0, a1 = float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])
eps, N, batch, kmax = float(sys.argv[8]), int(sys.argv[9]), int(sys.argv[10]), int(sys.argv[11])
ent = int.from_bytes(os.urandom(8), "little") if sys.argv[12] == "new" else int(sys.argv[12])
ent_v1 = int.from_bytes(os.urandom(8), "little")      # separate stream for the V1 replays (never the certificate's)
assert ent_v1 != ent
assert R < L and N % batch == 0
Dcalc = 4 + (2 * R) // L
assert Dcalc == D, (Dcalc, D)
assert a0 >= max(2, D - 1) and a1 >= 2 * D - 2


def sha(fn):
    return hashlib.sha256(open(os.path.join(root, fn), "rb").read()).hexdigest()


code = ["src/phwin.py", "src/certjoint.py", "src/certify.py", "src/an_cert.py", "src/platform_record.py",
        "src/replay_bad.py", "src/phwin_v1_9456781b.py", "src/make_prereg_d1.py",
        "tests/test_phwin.py", "tests/test_v1_classmajor.py", "tests/test_validations.py", "tests/test_v1_replay.py",
        "lemma_engine/t2final.py", "lemma_engine/norm3d.py", "lemma_engine/landing_exact.py",
        "lemma_engine/t2aniso.py", "lemma_engine/t2link.py", "lemma_engine/t2link_s.py", "lemma_engine/t2cert.py",
        "lemma_engine/t2cert_cubic.py", "lemma_engine/t2cert_cubic2.py"]
rec = {
    "name": "developer 2-d1-p%g" % p,
    "status": "DRAFT",
    "L": L, "R": R, "p": p,                     # read by certify.py, test_v1_replay.py, replay_bad.py
    "created_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    "purpose": "Certificate: P(bad(c)) <= eps_star for each of the 25 block types of the windowed decoder S3 "
               "(developer 1 stage 1 in 3D + levels a0, a1 + top matching, uniform weights) on the phenomenological "
               "decoding graph (planar code, one sector, data and measurement flips i.i.d. p, cubic lattice with "
               "smooth X and time sides and rough Y sides). With the 3D lemma (developer 5 Lemma T2* + end lemma, "
               "constants from lemma_engine/t2cert_cubic.py) this gives exponential decay of S3's failure "
               "probability at p, hence (ML optimality, degradation monotonicity in p) the optimal threshold "
               ">= p with confidence 1 - alpha_total.",
    "model": {"graph": "vertices (t, X, Y): 0 <= t < 5L (smooth), 0 <= X < 5L (smooth), Y unbounded (the certified "
                       "rows never see the rough sides: R < L); unit edges along t, X, Y; each edge flips "
                       "independently with probability p", "p": p},
    "decoder": {"L": L, "R": R, "D": D, "a0": a0, "a1": a1, "weights": "uniform (1) at every level",
                "window": "vertices within l_inf distance R of the block, clipped to the code; every window vertex "
                          "with an edge to a code vertex outside the window gets one boundary edge (weight 1)",
                "stage1": "PyMatching 2.4.0, Matching.from_check_matrix(H, weights=1, merge_strategy='disallow'), "
                          "nodes in C order of (t, X, Y) relative to the window corner, columns: t-edges, X-edges, "
                          "Y-edges (C order of their lower endpoint), then boundary edges (C order); "
                          "decode_to_edges_array; commit the edges whose lower endpoint lies in the block",
                "bad": "flagged(c) (residual D xor boundary(C0) meets c) or long(c) (an F = E xor C0 path with all "
                       "edges inside N_1(c), clipped to the code, joins c to a vertex at l_inf distance L from c)"},
    "independence": "bad(c) depends on the edges with an endpoint in the union of the windows of N_1(c); blocks at "
                    "block distance n have disjoint such sets iff (n - 3) L > 2 R; D = 4 + floor(2R/L) = %d" % D,
    "types": ["%d:%d" % (bt, bx) for bt in range(5) for bx in range(5)],
    "types_note": "bt = time block 0..4 (lo0, lo1, bulk, hi1, hi0), bx = X block 0..4 (L0, L1, bulk, R1, R0); "
                  "rough rows 0, 1, n_y-2, n_y-1 are declared bad (convention (i))",
    "design": "joint: one simulation = one error sample on the patch of the 5 x 5 x 3 blocks (X, t, Y rows -1, 0, 1) "
              "plus their windows and one margin layer; it gives one sample of every type (the 25 blocks of Y row 0)",
    "N": N, "batch": batch, "entropy": ent, "entropy_v1": ent_v1,
    "seeds": "simulation s uses numpy default_rng(SeedSequence([entropy, s])), s = 0 .. N-1; errors are the first "
             "draws (Ex, Ey, Et by rng.random(shape) < p)",
    "eps_star": eps, "alpha_total": 1e-9,
    "acceptance": "accept iff every chunk j = 0 .. N/batch - 1 is present and, for every type, the exact one-sided "
                  "Clopper-Pearson upper bound beta.ppf(1 - alpha_total/25, k + 1, N - k) <= eps_star; at this N "
                  "this is every k <= %d (src/an_cert.py)" % kmax,
    "K_accept": kmax,
    "stopping": "fixed N: every chunk is run and counted exactly once; no early stopping, no discarded or re-seeded "
                "chunks, no change of N, geometry, code or entropy after the first certificate chunk; a rejection "
                "closes this registration",
    "resume": "a crash or preemption resumes the missing chunks with the same driver and file; a line cut by a crash "
              "is ignored and its chunk redone; duplicate chunk records must agree exactly (an_cert.py asserts it); "
              "boxes run disjoint shards (j % NSHARDS == SHARD)",
    "driver": "src/certify.py PREREG OUT WORKERS [SHARD NSHARDS]; analysis: src/an_cert.py PREREG OUT...",
    "code_sha256": {fn: sha(fn) for fn in code},
    "validations": "V1 tests/test_v1_classmajor.py (class-major == block-major bitwise, determinism; rerun on each "
                   "box), V2-V4 + V6 tests/test_validations.py, tests/test_phwin.py; outputs hashed in the freeze "
                   "record",
}
json.dump(rec, open(out, "w"), indent=1)
print(json.dumps(dict(out=out, entropy=ent, D=D, N=N, batch=batch, kmax=kmax)))
