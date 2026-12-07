#!/bin/bash
# vsuite_c105_v3.sh = vsuite_c105_v2.sh (REDACTED_SHA) with REDACTED_NAME's R-frame V5r2-side pair S_V5r2_R_Rm6 and S_V5r2_R_Rm4
# (v5r2_side.py 0.105 5 6 Rm 7 3 16 5102 R R0; REDACTED_NAME's yes, REDACTED_NAME's word 2026-11-28); nothing else changed. REDACTED_NAME desk, written by successor REDACTED_NAME.
# vsuite_c105_v2.sh = vsuite_c105.sh (REDACTED_SHA) with the per-job guard cap 0.40 core-h and timeout -k 10 1785 for every job (REDACTED_NAME's R2
# word 2026-11-28: run 1 lost S_V5r2_Rm6 to the 0.15 cap on the host00); nothing else changed. REDACTED_NAME desk, written by successor REDACTED_NAME.
# The host00 V-suite of the q = .105 certificate (REG_q105 Sec. 5 and 8 row 6: C-V1, C-V2, C-V5r2 and C-V6 at q = .105,
# each with its S1 side-frame variant, on the snapshot the kit manifest freezes; REDACTED_NAME desk, written by successor REDACTED_NAME;
# q = .104's cert104/c104/kit/vsuite_c104.sh REDACTED_SHA at q .105, with RUNNER_FORMS_c105_v1.md's R1 forms).
# One job per call, from the frozen snapshot SNAP (checked against SNAP/SHA256SUMS before every job), threads 1, in its own
# systemd scope (one core, MemoryMax 16G, no swap) under coreh_guard_v2 (cap 0.40 core-h) and timeout -k 10 1785. The first
# job writes OUTDIR/SNAPSHOT.txt = "snapshot sha256=<SNAP/SHA256SUMS sha256>"; every later job refuses another snapshot.
# Writes OUTDIR/JOB.txt (single-type jobs) or OUTDIR/side/JOB.out (side jobs), each with .err, .guard and .cmd (the
# command, naming the snapshot's physical path). Jobs, with q = .102's seeds:
#   V1_L8 V1_L16 V1_L24           kit/v1_battery_c105.sh SNAP L OUTDIR/v1 (seed 777, 3 per type, post3rc a == b == post3r)
#   V2_L8 V2_L16 V2_L24           vrun_r2.py T v2_translate_r.py 0.105 L R R R+1 10 2102
#   V5r2                          vrun_r2.py T kit/test_v5r2_c105.py
#   V6_L8                         vrun_r2.py F v6_gauge_r.py 0.105 8 11 11 12 100 6102 (all seven types)
#   V6_L16_<type> V6_L24_<type>   vrun_r2.py F v6_gauge_r.py 0.105 L R R R+1 100 6102 <type>
#   side jobs (REDACTED_NAME's s1drv/ scripts from the kit folder, run through the snapshot's vrun_r2.py; parameters after
#   REDACTED_NAME's suggested V-suite list, STATUS_REDACTED_LABEL 07:51:25Z; REDACTED_NAME and REDACTED_NAME to confirm before the registered run):
#   S_V2_L<L>_<F>                 vrun_r2.py T s1drv/v2_translate_side.py 0.105 L R R R+1 10 2102 FRAME TARGETS
#   S_V6_L<L>_<F>                 vrun_r2.py F s1drv/v6_gauge_side.py 0.105 L R R R+1 20 6102 FRAME TARGETS
#                                 L 8, 16, 24; F = Lfull (L: L0,L1,L2,bulk), Rfull (R: R0,R1,R2,bulk), bulk (bulk: bulk),
#                                 Lrl (L: L0,L1,L2) and Rrl (R: R0,R1,R2)
#   S_V5r2_Rm6 S_V5r2_Rm4         vrun_r2.py T s1drv/v5r2_side.py 0.105 5 6 Rm 7 3 16 5102 L L0,L1,L2,bulk
#   S_V5r2_R_Rm6 S_V5r2_R_Rm4     vrun_r2.py T s1drv/v5r2_side.py 0.105 5 6 Rm 7 3 16 5102 R R0 (v3: R0's columns 8-9 at the right boundary)
#   all                           every job above in this order, one after another (each in its own scope and guard)
# The verdicts: kit/verdict_c105_v2.py C-V1 | C-V2 | C-V5r2 | C-V6 GATES_DIR OUTDIR OUTDIR/side SNAP/SHA256SUMS.
# usage: kit/vsuite_c105.sh SNAP OUTDIR JOB
set -u
SNAP=$(cd "${1:?SNAP}" && pwd -P) || exit 2
OUT=${2:?OUTDIR}; JOB=${3:?JOB}
KD=$(cd "$(dirname "$0")" && pwd -P)
SIDE=$(cd "$KD/../s1drv" && pwd -P) || exit 2
G=REDACTED_PATH/cc50/rung3/shared_tools/coreh_guard_v2_20261023T0655Z/coreh_guard_v2.py
PY=REDACTED_PATH/venv/bin/python
TYPES="bulk L0 L1 L2 R0 R1 R2"
SIDEJ="$(for L in 8 16 24; do for f in Lfull Rfull bulk Lrl Rrl; do echo S_V2_L${L}_$f; done; done) $(for L in 8 16 24; do for f in Lfull Rfull bulk Lrl Rrl; do echo S_V6_L${L}_$f; done; done) S_V5r2_Rm6 S_V5r2_Rm4 S_V5r2_R_Rm6 S_V5r2_R_Rm4"
[ -f "$SNAP/SHA256SUMS" ] && [ -f "$SNAP/vrun_r2.py" ] || { echo "$SNAP is not a snapshot"; exit 2; }
if [ "$JOB" = all ]; then
  rc=0
  for j in V1_L8 V1_L16 V1_L24 V2_L8 V2_L16 V2_L24 V5r2 V6_L8 $(for L in 16 24; do for t in $TYPES; do echo V6_L${L}_$t; done; done) $SIDEJ; do
    bash "$0" "$SNAP" "$OUT" "$j" || rc=1
  done
  exit $rc
fi
mkdir -p "$OUT/side" || exit 3
case "$JOB" in S_*) F=$OUT/side/$JOB.out ;; *) F=$OUT/$JOB.txt ;; esac
[ -e "$F" ] && { echo "refusing to overwrite $F"; exit 3; }
(cd "$SNAP" && sha256sum -c --quiet SHA256SUMS) || { echo "$SNAP does not match its SHA256SUMS"; exit 5; }
SS="snapshot sha256=$(sha256sum < "$SNAP/SHA256SUMS" | cut -d' ' -f1)"
if [ -e "$OUT/SNAPSHOT.txt" ]; then
  [ "$(cat "$OUT/SNAPSHOT.txt")" = "$SS" ] || { echo "$OUT holds another snapshot's jobs: $(cat "$OUT/SNAPSHOT.txt")"; exit 5; }
else
  echo "$SS" > "$OUT/SNAPSHOT.txt"
fi
tg() { case $1 in Lfull) echo "L L0,L1,L2,bulk" ;; Rfull) echo "R R0,R1,R2,bulk" ;; bulk) echo "bulk bulk" ;; Lrl) echo "L L0,L1,L2" ;; Rrl) echo "R R0,R1,R2" ;; *) return 1 ;; esac; }
case "$JOB" in
  V1_L8|V1_L16|V1_L24) L=${JOB#V1_L}; CMD=(bash "$KD/v1_battery_c105.sh" "$SNAP/" "$L" "$OUT/v1") ;;   # SNAP/ : the .cmd names the snapshot path + / (the verdict's check)
  V2_L8|V2_L16|V2_L24) L=${JOB#V2_L}; R=$((3 * L / 2 - 1)); CMD=("$PY" -I -B "$SNAP/vrun_r2.py" T v2_translate_r.py 0.105 $L $R $R $((R + 1)) 10 2102) ;;
  V5r2) CMD=("$PY" -I -B "$SNAP/vrun_r2.py" T "$KD/test_v5r2_c105.py") ;;
  V6_L8) CMD=("$PY" -I -B "$SNAP/vrun_r2.py" F v6_gauge_r.py 0.105 8 11 11 12 100 6102) ;;
  V6_L16_*|V6_L24_*)
    x=${JOB#V6_L}; L=${x%%_*}; t=${x#*_}; R=$((3 * L / 2 - 1))
    case " $TYPES " in *" $t "*) ;; *) echo "unknown type $t"; exit 2 ;; esac
    CMD=("$PY" -I -B "$SNAP/vrun_r2.py" F v6_gauge_r.py 0.105 $L $R $R $((R + 1)) 100 6102 $t) ;;
  S_V2_L*|S_V6_L*)
    v=${JOB:2:2}; x=${JOB#S_V?_L}; L=${x%%_*}; f=${x#*_}; R=$((3 * L / 2 - 1))
    case " 8 16 24 " in *" $L "*) ;; *) echo "unknown geometry $L"; exit 2 ;; esac
    ft=$(tg "$f") || { echo "unknown frame $f"; exit 2; }
    if [ "$v" = V2 ]; then CMD=("$PY" -I -B "$SNAP/vrun_r2.py" T "$SIDE/v2_translate_side.py" 0.105 $L $R $R $((R + 1)) 10 2102 $ft)
    else CMD=("$PY" -I -B "$SNAP/vrun_r2.py" F "$SIDE/v6_gauge_side.py" 0.105 $L $R $R $((R + 1)) 20 6102 $ft); fi ;;
  S_V5r2_Rm6|S_V5r2_Rm4) CMD=("$PY" -I -B "$SNAP/vrun_r2.py" T "$SIDE/v5r2_side.py" 0.105 5 6 ${JOB#S_V5r2_Rm} 7 3 16 5102 L L0,L1,L2,bulk) ;;
  S_V5r2_R_Rm6|S_V5r2_R_Rm4) CMD=("$PY" -I -B "$SNAP/vrun_r2.py" T "$SIDE/v5r2_side.py" 0.105 5 6 ${JOB#S_V5r2_R_Rm} 7 3 16 5102 R R0) ;;
  *) echo "unknown job $JOB"; exit 2 ;;
esac
echo "${CMD[*]}" > "$F.cmd"
"$PY" -I -B "$G" "$F.guard" 0.40 --run -- sudo -n systemd-run --scope --quiet --uid=$(id -u) --gid=$(id -g) \
  --unit=qec-REDACTED_NAME-vs105-$(date -u +%s)-$$ -p MemoryMax=16G -p MemorySwapMax=0 -p CPUQuota=100% -- \
  env HOME=$HOME PATH=$PATH OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 \
  OPENBLAS_CORETYPE=REDACTED_BLAS_KERNEL S3P_MARG=ndr16 S3P_NO_MWPM=1 PYTHONDONTWRITEBYTECODE=1 timeout -k 10 1785 "${CMD[@]}" > "$F" 2> "$F.err"
rc=$?
echo "rc=$rc $(date -u +%H:%M:%SZ) $JOB: $(tail -1 "$F" | cut -c1-200)"
exit $rc
