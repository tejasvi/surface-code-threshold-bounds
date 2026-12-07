"""Truncate a chunk file after its last newline (a preempted box can leave a partial last record)."""
import sys, os
p = sys.argv[1]
if os.path.exists(p) and os.path.getsize(p) > 0:
    b = open(p, "rb").read()
    if not b.endswith(b"\n"):
        k = b.rfind(b"\n")
        open(p, "wb").write(b[:k + 1] if k >= 0 else b"")
