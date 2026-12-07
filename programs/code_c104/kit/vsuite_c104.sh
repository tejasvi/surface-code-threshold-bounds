#!/bin/bash
# The host00 V-suite of the q = .104 certificate (REG_q104 Sec. 5 and 8: C-V1, C-V2, C-V5r2 and C-V6 at q = .104 on the
# snapshot the kit manifest freezes, via vrun_r2, at the small geometries (8, 11), (16, 23), (24, 35), R = 1.5L - 1;
# q = .102's V-suite scripts and parameters, as q = .103's cert103/c103/vsuite/run_v103.sh ran them on its tree copy).
# One job per call, from the frozen snapshot SNAP (its root holds the mpk2 tree byte-identical; checked against
# SNAP/SHA256SUMS before every job), threads 1, in its own systemd scope (one core, MemoryMax 16G, no swap) under
# coreh_guard_v2 (cap 0.15 core-h) and timeout -k 10 585.  The first job writes OUTDIR/SNAPSHOT.txt ("snapshot SNAP
# SHA256SUMS sha256 <hex>"); every later job refuses another snapshot.  Writes OUTDIR/JOB.txt (stdout; refuses to
# overwrite), JOB.txt.err, JOB.txt.guard and JOB.txt.cmd (the command, for the verdict).  Jobs, with q = .102's seeds:
#   V1_L8 V1_L16 V1_L24             kit/v1_battery_c104.sh SNAP L OUTDIR/v1 (seed 777, 3 per type, post3rc a == b == post3r)
#   V2_L8 V2_L16 V2_L24             vrun_r2.py T v2_translate_r.py 0.104 L R R R+1 10 2102
#   V5r2                            vrun_r2.py T kit/test_v5r2_c104.py
#   V6_L8                           vrun_r2.py F v6_gauge_r.py 0.104 8 11 11 12 100 6102 (all seven types)
#   V6_L16_<type> V6_L24_<type>     vrun_r2.py F v6_gauge_r.py 0.104 L R R R+1 100 6102 <type>
#   all                             every job above in this order, one after another (each in its own scope and guard)
# The verdicts: kit/verdict_c104.py C-V1 | C-V2 | C-V5r2 | C-V6 GATES_DIR OUTDIR SNAP/SHA256SUMS.
# usage: kit/vsuite_c104.sh SNAP OUTDIR JOB
set -u
SNAP=$(cd "${1:?SNAP}" && pwd) || exit 2
OUT=${2:?OUTDIR}; JOB=${3:?JOB}
KD=$(cd "$(dirname "$0")" && pwd)
G=REDACTED_PATH/cc50/rung3/shared_tools/coreh_guard_v2_20261023T0655Z/coreh_guard_v2.py
PY=REDACTED_PATH/venv/bin/python
TYPES="bulk L0 L1 L2 R0 R1 R2"
[ -f "$SNAP/SHA256SUMS" ] && [ -f "$SNAP/vrun_r2.py" ] || { echo "$SNAP is not a snapshot"; exit 2; }
if [ "$JOB" = all ]; then
  rc=0
  for j in V1_L8 V1_L16 V1_L24 V2_L8 V2_L16 V2_L24 V5r2 V6_L8 $(for L in 16 24; do for t in $TYPES; do echo V6_L${L}_$t; done; done); do
    bash "$0" "$SNAP" "$OUT" "$j" || rc=1
  done
  exit $rc
fi
mkdir -p "$OUT" || exit 3
F=$OUT/$JOB.txt
[ -e "$F" ] && { echo "refusing to overwrite $F"; exit 3; }
(cd "$SNAP" && sha256sum -c --quiet SHA256SUMS) || { echo "$SNAP does not match its SHA256SUMS"; exit 5; }
SS="snapshot $SNAP SHA256SUMS sha256 $(sha256sum < "$SNAP/SHA256SUMS" | cut -d' ' -f1)"
if [ -e "$OUT/SNAPSHOT.txt" ]; then
  [ "$(cat "$OUT/SNAPSHOT.txt")" = "$SS" ] || { echo "$OUT holds another snapshot's jobs: $(cat "$OUT/SNAPSHOT.txt")"; exit 5; }
else
  echo "$SS" > "$OUT/SNAPSHOT.txt"
fi
case "$JOB" in
  V1_L8|V1_L16|V1_L24) L=${JOB#V1_L}; CMD=(bash "$KD/v1_battery_c104.sh" "$SNAP" "$L" "$OUT/v1") ;;
  V2_L8|V2_L16|V2_L24) L=${JOB#V2_L}; R=$((3 * L / 2 - 1)); CMD=("$PY" -I -B "$SNAP/vrun_r2.py" T v2_translate_r.py 0.104 $L $R $R $((R + 1)) 10 2102) ;;
  V5r2) CMD=("$PY" -I -B "$SNAP/vrun_r2.py" T "$KD/test_v5r2_c104.py") ;;
  V6_L8) CMD=("$PY" -I -B "$SNAP/vrun_r2.py" F v6_gauge_r.py 0.104 8 11 11 12 100 6102) ;;
  V6_L16_*|V6_L24_*)
    x=${JOB#V6_L}; L=${x%%_*}; t=${x#*_}; R=$((3 * L / 2 - 1))
    case " $TYPES " in *" $t "*) ;; *) echo "unknown type $t"; exit 2 ;; esac
    CMD=("$PY" -I -B "$SNAP/vrun_r2.py" F v6_gauge_r.py 0.104 $L $R $R $((R + 1)) 100 6102 $t) ;;
  *) echo "unknown job $JOB"; exit 2 ;;
esac
echo "${CMD[*]}" > "$F.cmd"
"$PY" -I -B "$G" "$F.guard" 0.15 --run -- sudo -n systemd-run --scope --quiet --uid=$(id -u) --gid=$(id -g) \
  --unit=qec-REDACTED_NAME-vs104-$(date -u +%s)-$$ -p MemoryMax=16G -p MemorySwapMax=0 -p CPUQuota=100% -- \
  env HOME=$HOME PATH=$PATH OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 \
  OPENBLAS_CORETYPE=REDACTED_BLAS_KERNEL S3P_MARG=ndr16 S3P_NO_MWPM=1 PYTHONDONTWRITEBYTECODE=1 timeout -k 10 585 "${CMD[@]}" > "$F" 2> "$F.err"
rc=$?
echo "rc=$rc $(date -u +%H:%M:%SZ) $JOB: $(tail -1 "$F" | cut -c1-200)"
exit $rc
