#!/bin/bash
# test_vsuite_c105_v3.sh = test_vsuite_c105_v2b.sh (REDACTED_SHA) for kit/vsuite_c105_v3.sh and kit/verdict_c105_v5.py: T1 and T5 count
# 34 side jobs (56 guards), T7 C-V5r2 FAILs without the R pair, T8 the C-V5r2 PASS line is REDACTED_NAME's form. REDACTED_NAME desk, written by successor REDACTED_NAME.
# test_vsuite_c105_v2b.sh = test_vsuite_c105_v2.sh (REDACTED_SHA) with T6 fixed: only the runner's code lines (comment lines left
# out) must hold timeout -k 10 1785, once (v2's T6 also counted the runner's own header line, a test bug). REDACTED_NAME desk, written by successor REDACTED_NAME.
# test_vsuite_c105_v2.sh = test_vsuite_c105.sh (REDACTED_SHA) for kit/vsuite_c105_v2.sh, verdicts by kit/verdict_c105_v4.py, plus T5 (every
# job's .guard at cap 0.400 core-h) and T6 (the runner holds timeout -k 10 1785, no 585). REDACTED_NAME desk, written by successor REDACTED_NAME.
# test_vsuite_c105.sh (REDACTED_NAME desk, written by successor REDACTED_NAME): the dry round-trip test of kit/vsuite_c105.sh (R1) on the
# host00: a fake snapshot (kit/stub_vrun_r2_c105.py as its vrun_r2.py, and its SHA256SUMS) and the runner's real job set,
# scopes, guards, command files and kit/v1_battery_c105.sh; then kit/verdict_c105_v2.py C-V1, C-V2, C-V5r2 and C-V6 on its
# output. No engine runs and no box. Checks:
#   T1 "all" exits 0: SNAPSHOT.txt in the one-line form; 22 single-type .txt jobs, each with .cmd and .guard; 32 side .out
#   T2 the four verdicts PASS
#   T3 a second fake snapshot whose stub reports one V6-side mismatch: C-V6 FAIL, C-V1 PASS
#   T4 a job into an OUTDIR of another snapshot is refused (exit 5); a job name not in the list is refused (exit 2)
# usage: kit/test_vsuite_c105.sh OUT_DIR   (OUT_DIR must not exist; the only folder written)
set -u
T=${1:?outdir}
KD=$(cd "$(dirname "$0")" && pwd -P)
[ -e "$T" ] && { echo "$T exists"; exit 5; }
case "$T" in REDACTED_PATH/cert105/?*) ;; *) echo "OUT_DIR must be under REDACTED_NAME/cert105"; exit 5 ;; esac
PY=REDACTED_PATH/venv/bin/python
fails=0
check() { if eval "$2"; then echo "PASS $1"; else echo "FAIL $1"; fails=$((fails + 1)); fi; }
mksnap() {  # mksnap DIR [FAIL_SCRIPT]
  mkdir -p "$1" || exit 3
  cp "$KD/stub_vrun_r2_c105.py" "$1/vrun_r2.py"
  [ -n "${2:-}" ] && echo "$2" > "$1/STUB_FAIL"
  (cd "$1" && sha256sum vrun_r2.py > SHA256SUMS)
}
verd() { $PY -I -B "$KD/verdict_c105_v5.py" "$1" "$2" "$3" "$3/side" "$4/SHA256SUMS" > /dev/null 2>&1; echo $?; }
mksnap $T/snap
bash "$KD/vsuite_c105_v3.sh" $T/snap $T/vs all > $T/vs_all.out 2>&1; rc=$?
SNAPP=$(cd $T/snap && pwd -P)
check "T1 all exits 0; SNAPSHOT.txt one-line form; 22 jobs with .cmd/.guard; 34 side outputs" "[ $rc = 0 ] && [ \"\$(cat $T/vs/SNAPSHOT.txt)\" = \"snapshot sha256=\$(sha256sum < $T/snap/SHA256SUMS | cut -d' ' -f1)\" ] && [ \$(ls $T/vs/*.txt | command grep -v SNAPSHOT | wc -l) = 22 ] && [ \$(ls $T/vs/*.txt.cmd | wc -l) = 22 ] && [ \$(ls $T/vs/*.txt.guard | wc -l) = 22 ] && [ \$(ls $T/vs/side/*.out | wc -l) = 34 ]"
check "T1 every single-type .cmd names the snapshot's physical path followed by /" "[ \$(command grep -l \"$SNAPP/\" $T/vs/*.txt.cmd | wc -l) = 22 ]"
for g in C-V1 C-V2 C-V5r2 C-V6; do
  r=$(verd $g $T/g_ok $T/vs $T/snap)
  check "T2 $g PASS on the runner's output ($(head -1 $T/g_ok/$g.txt 2>/dev/null | cut -c1-90))" "[ $r = 0 ]"
done
mkdir -p $T/vs_noR/side && for f in $T/vs/*.txt $T/vs/*.txt.cmd $T/vs/*.txt.guard; do cp "$f" $T/vs_noR/; done
for f in $T/vs/side/*; do case "$(basename "$f")" in S_V5r2_R_*) ;; *) cp "$f" $T/vs_noR/side/ ;; esac; done
r7=$(verd C-V5r2 $T/g_noR $T/vs_noR $T/snap)
check "T7 without the R pair (side outputs copied without S_V5r2_R_*): C-V5r2 FAIL" "[ $r7 = 3 ]"
r8=$($PY -I -c 'import re, sys; l = open(sys.argv[1]).readline().rstrip("\n"); print(0 if re.fullmatch(r"PASS C-V5r2 q=0\.105 kit=" + sys.argv[2] + r" eng=code_r2 windows=\d+ worst=\S+ tol=1e-10 side=L5:6:6,L5:6:4,R5:6:6,R5:6:4 side_windows=\d+ side_worst=\S+ outs=[0-9a-f]{16}", l) else 1)' $T/g_ok/C-V5r2.txt "$(sha256sum < $T/snap/SHA256SUMS | cut -c1-8)")
check "T8 the C-V5r2 PASS line is REDACTED_NAME's form (side=L5:6:6,L5:6:4,R5:6:6,R5:6:4; kit = the snapshot's sha8)" "[ $r8 = 0 ]"
mksnap $T/snap_bad v6_gauge_side.py
bash "$KD/vsuite_c105_v3.sh" $T/snap_bad $T/vs_bad all > $T/vs_bad.out 2>&1
r1=$(verd C-V6 $T/g_bad $T/vs_bad $T/snap_bad); r2=$(verd C-V1 $T/g_bad $T/vs_bad $T/snap_bad)
check "T3 a planted V6-side mismatch: C-V6 FAIL, C-V1 PASS" "[ $r1 = 3 ] && [ $r2 = 0 ]"
bash "$KD/vsuite_c105_v3.sh" $T/snap_bad $T/vs V2_L8 > $T/t4a.out 2>&1; ra=$?
bash "$KD/vsuite_c105_v3.sh" $T/snap $T/vs2 V9_L8 > $T/t4b.out 2>&1; rb=$?
check "T4 another snapshot's OUTDIR refused (exit 3 or 5: V2_L8.txt exists or snapshot differs); an unknown job exit 2" "{ [ $ra = 5 ] || [ $ra = 3 ]; } && [ $rb = 2 ]"
check "T5 every job's .guard header at cap 0.400 core-h (22 + 34)" "[ \$(head -q -n 1 $T/vs/*.txt.guard $T/vs/side/*.out.guard | command grep -c \"cap 0.400 core-h\") = 56 ]"
check "T6 the runner's code lines (comment lines left out) hold timeout -k 10 1785 once; no 585 anywhere" "[ \$(command grep -v '^#' $KD/vsuite_c105_v3.sh | command grep -c \"timeout -k 10 1785 \") = 1 ] && [ \$(command grep -c \"585\" $KD/vsuite_c105_v3.sh) = 0 ]"
echo "fails $fails"
[ $fails = 0 ] && echo "VSUITE C105 V3 DRY TEST PASS" || echo "VSUITE C105 V3 DRY TEST FAIL"
exit $fails
