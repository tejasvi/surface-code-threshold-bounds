"""developer 2: memory-lean joint (25-type) engine for the D1 certificate.
Uses phwin.Patch(lazy=True) and Patch.stage1_batch: window classes are processed one at a time over a batch of
samples (one class's matching alive at a time). Decoder, commit rule and events are phwin's.
Simulation s uses numpy default_rng(SeedSequence([entropy, s])); its errors are the first draws (Patch.sample), so
they are regenerated for the events instead of being stored.
run_batch(entropy, sims) -> list of (s, {(bt, bx): (flagged, long)})."""
from __future__ import annotations

import gc
import numpy as np
import phwin


class JointEngine:
    def __init__(self, L, R, p, nX=5, nT=5):
        self.targets = [(bt, bx) for bt in range(nT) for bx in range(nX)]
        self.P = phwin.Patch(L, R, nX, nT, self.targets, p, lazy=True)

    def run_batch(self, entropy, sims):
        P = self.P
        Ds = []
        for s in sims:
            rng = np.random.default_rng(np.random.SeedSequence([entropy, s]))
            Ex, Ey, Et = P.sample(rng)
            Ds.append(P.boundary(Ex, Ey, Et, P.shape))
            del Ex, Ey, Et
        C0s = P.stage1_batch(Ds)
        gc.collect()
        out = []
        for s, D, C0 in zip(sims, Ds, C0s):
            rng = np.random.default_rng(np.random.SeedSequence([entropy, s]))
            Ex, Ey, Et = P.sample(rng)
            out.append((s, P.events(Ex, Ey, Et, D, *C0)))
        return out
