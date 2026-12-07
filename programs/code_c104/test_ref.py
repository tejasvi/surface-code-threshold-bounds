"""REDACTED_NAME check of fastbuild.reference_fast vs REDACTED_NAME's WindowSampler.reference (snapshot): identical (c0b, c0c) for
random window syndromes on rectangles with all sides open, some sides closed (cut multiplicity 0), and the branches
that fall back to REDACTED_NAME's code (no fully open side; closed rectangle with an even syndrome).
python test_ref.py SNAPDIR ntrials"""
import sys, os
snap = os.path.abspath(sys.argv[1])
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, snap)
import numpy as np
import dual_rect
from dual_rect import RectKW, window_cutmult
import fastbuild
orig = dual_rect.WindowSampler.reference
nt = int(sys.argv[2])
rng = np.random.default_rng(16)
ok = True; cnt = 0
for (nx, ny) in ((2, 2), (3, 7), (8, 5), (17, 17), (40, 33), (70, 70)):
    kw = RectKW(nx, ny)
    base = window_cutmult(nx, ny)
    variants = {"open": base.copy()}
    for k, sl in (("L", (0, slice(None))), ("R", (nx - 1, slice(None))), ("B", (slice(None), 0)), ("T", (slice(None), ny - 1))):
        c = base.copy(); c[sl] = 0; variants["closed" + k] = c
    c = base.copy(); c[0, :] = 0; c[:, 0] = 0; variants["closedLB"] = c
    c = np.zeros_like(base); c[nx - 1, ny // 2] = 1; variants["one-bundle"] = c       # partial: L-path branch
    variants["closed"] = np.zeros_like(base)                                           # pairing branch
    for name, cm in variants.items():
        for t in range(nt):
            dens = rng.choice([0.0, 0.05, 0.3, 0.5, 1.0])
            D = rng.random((nx, ny)) < dens
            if name == "closed" and D.sum() % 2:
                D[0, 0] ^= True
            r1 = orig(None, kw, D, cm)
            r2 = fastbuild.reference_fast(None, kw, D, cm) if fastbuild._ORIG else None
            if r2 is None:
                fastbuild._ORIG["reference"] = orig
                r2 = fastbuild.reference_fast(None, kw, D, cm)
            same = np.array_equal(r1[0], r2[0]) and np.array_equal(r1[1], r2[1])
            ok &= same; cnt += 1
            if not same:
                print(f"MISMATCH {nx}x{ny} {name} trial {t} density {dens}")
print(f"{cnt} cases: {'ALL IDENTICAL' if ok else 'MISMATCH'}")
