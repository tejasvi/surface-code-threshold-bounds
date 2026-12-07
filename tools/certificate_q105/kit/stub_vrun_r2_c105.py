"""REDACTED_NAME desk (written by successor REDACTED_NAME): a STUB of the snapshot's vrun_r2.py for kit/test_vsuite_c105.sh only (never in
a kit): it prints, from its arguments, the result lines the real scripts print (RUNNER_FORMS_c105_v1.md R1), so that the
runner's job set, file layout and command files can be round-tripped through kit/verdict_c105_v2.py without the engine.
test_v5r2_c105.py's window lines are built from the window list read out of that real script (its q values included).
A file STUB_FAIL beside this stub naming a script basename makes that script's line report one mismatch.
usage (as vrun_r2.py): python STUB T|F SCRIPT ARG..."""
import ast, os, re, sys

here = os.path.dirname(os.path.abspath(__file__))
fail = open(os.path.join(here, "STUB_FAIL")).read().strip() if os.path.exists(os.path.join(here, "STUB_FAIL")) else ""
mode, script, a = sys.argv[1], sys.argv[2], sys.argv[3:]
b = os.path.basename(script)
bad = 1 if b == fail else 0
TYPES = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
if b == "v1_types_c.py":
    print(f"STUB v1 q={float(a[1])} L={a[2]} type={a[8]}")
elif b == "v2_translate_r.py":
    print(f"V2 mismatching trials: {bad} of {a[5]}")
elif b == "test_v5r2_c105.py":
    wl = re.search(r"for n, q, nedge, closed in (\[.*?\]):", open(script).read()).group(1)
    for n, q, ne, cl in ast.literal_eval(wl):
        print(f"n={n} q={q} closed-left={cl}: {ne} bulk edges, max |P_r2 - P_tm| = 1.0e-12; max |P_r2 - P_nd(real, 16)| = 2.0e-13")
    print("V5r2 worst", 1e-12, "max |P_r2 - P_nd|", 2e-13)
elif b == "v6_gauge_r.py":
    q, L, R, Rm, mb = float(a[0]), *a[1:5]
    ts = TYPES if len(a) < 8 else [a[7]]
    print(f"V6 q={q} L={L} R={R} Rm={Rm} mband={mb} types={ts} samples/type=100: {700 if len(ts) == 7 else 400} decodes compared; "
          f"output mismatches {bad}, weight mismatches 0, flag/nres mismatches 0")
elif b == "v2_translate_side.py":
    print(f"V2-side q={float(a[0])} L={a[1]} R={a[2]} Rm={a[3]} mband={a[4]} frame={a[7]} targets={a[8]} seed={a[6]}: "
          f"mismatching trials {bad} of {a[5]}")
elif b == "v5r2_side.py":
    print(f"V5r2-side q={float(a[0])} L={a[1]} R={a[2]} Rm={a[3]} mband={a[4]} frame={a[8]} targets={a[9]} samples={a[5]} "
          f"seed={a[7]}: windows 40, edges 640, worst {1e-12 if not bad else 1e-9:.3e} (tol 1e-10)")
elif b == "v6_gauge_side.py":
    print(f"V6-side q={float(a[0])} L={a[1]} R={a[2]} Rm={a[3]} mband={a[4]} frame={a[7]} targets={a[8]} samples={a[5]} "
          f"seed={a[6]}: {4 * int(a[5])} decodes compared; output mismatches {bad}, weight mismatches 0, flag/nres mismatches "
          f"0; long/reach differences (E-dependent, informational) 0")
else:
    sys.exit(f"stub vrun_r2: unknown script {b}")
print(f"vrun_r2: STUB {mode} {b}")
