"""developer 2 V1-style check: class-major batched stage 1 (certjoint.JointEngine / Patch.stage1_batch) equals block-major
stage 1 (Patch.stage1 with cached matchings) BITWISE on the C0 arrays and on all 25 block events; and both equal a
second run (determinism).  Also checks that the refactored phwin gives the same events as the frozen pilot version
phwin_v1_9456781b.py on the same samples.
usage: python test_v1_classmajor.py L R p NSIM ENTROPY"""
import sys
sys.dont_write_bytecode = True
SRC = __import__("os").path.join(__import__("os").path.dirname(__import__("os").path.dirname(
    __import__("os").path.abspath(__file__))), "src")                      # ../src relative to this test
sys.path.insert(0, SRC)
import importlib.util
import numpy as np
import phwin, certjoint

L, R, p, ns, ent = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
J = certjoint.JointEngine(L, R, p)
targets = J.targets
PE = phwin.Patch(L, R, 5, 5, targets, p)              # eager, block-major
spec = importlib.util.spec_from_file_location("phwin_v1", SRC + "/phwin_v1_9456781b.py")
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
PO = old.Patch(L, R, 5, 5, targets, p)
sims = list(range(ns))
bj = J.run_batch(ent, sims)
bj2 = J.run_batch(ent, sims)
nbad_c0 = nbad_ev = nbad_old = nbad_det = 0
nflag = 0
for (s, evJ), (s2, evJ2) in zip(bj, bj2):
    rng = np.random.default_rng(np.random.SeedSequence([ent, s]))
    Ex, Ey, Et = PE.sample(rng)
    D = PE.boundary(Ex, Ey, Et, PE.shape)
    C0e = PE.stage1(D)
    C0b = PE.stage1_batch([D])[0]
    if not all(np.array_equal(a, b) for a, b in zip(C0e, C0b)):
        nbad_c0 += 1
    evE = PE.events(Ex, Ey, Et, D, *C0e)
    if evE != evJ:
        nbad_ev += 1
    if evJ != evJ2:
        nbad_det += 1
    C0o = PO.stage1(D)
    if not all(np.array_equal(a, b) for a, b in zip(C0e, C0o)) or PO.events(Ex, Ey, Et, D, *C0o) != evE:
        nbad_old += 1
    nflag += sum(f for f, lg in evE.values())
print("sims", ns, "C0 class-major vs block-major mismatches", nbad_c0, "; events mismatches", nbad_ev,
      "; rerun mismatches", nbad_det, "; vs frozen pilot phwin mismatches", nbad_old, "; flagged events", nflag)
print("VERDICT:", "PASS" if nbad_c0 == nbad_ev == nbad_det == nbad_old == 0 else "FAIL")
