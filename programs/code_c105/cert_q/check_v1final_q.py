"""Launch gate (REG_q102_D6_v1 Sec. 5, 8): V1-final at the registered (q, L, R, Rm, mband), 3 samples per type x 7 types,
seed 777 (cert_q/v1_final_q.py), run on two certificate boxes with bitwise-identical outputs.  prereg_q103/V1FINAL_OK
holds one line per box: <box> <sha256 of the v1-final output> <q L R Rm mband nsamp_per_type seed>.  Pass iff >= 2
distinct boxes, one hash, and the parameters equal the registration's (nsamp_per_type 3, seed 777).
usage: check_v1final_q.py prereg.json V1FINAL_OK"""
import sys, json
reg = json.load(open(sys.argv[1]))
rows = [l.split() for l in open(sys.argv[2]) if l.strip()]
want = (float(reg["q"]), int(reg["L"]), int(reg["R"]), int(reg["Rm"]), int(reg["mband"]), 3, 777)
boxes, hashes = {r[0] for r in rows}, {r[1] for r in rows}
params_ok = len(rows) > 0 and all((float(r[2]), *map(int, r[3:9])) == want for r in rows)
ok = len(boxes) >= 2 and len(hashes) == 1 and params_ok
print("V1-final gate:", "PASS" if ok else "FAIL", f"boxes {sorted(boxes)}, hashes {len(hashes)}, params {'ok' if params_ok else 'MISMATCH'}")
sys.exit(0 if ok else 3)
