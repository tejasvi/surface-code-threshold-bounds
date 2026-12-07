#!/bin/bash
# check_r5_c105.sh (REDACTED_NAME desk, written by successor REDACTED_NAME): the R5 check of RUNNER_FORMS_c105_v1.md on the host00, no box:
# the stall gate's and g8's forms, which stay unchanged, are what kit/verdict_c105_v2.py parses.
#   S1 the final pin's own cert_q/stall_check_q.py --selftest passes
#   S2 stall_check_q.py on planted job outputs at (24, 35), seed 9412404, cap 600 s, n 3 (every job done) writes
#      STALL_GATE.txt; C-G3 on it PASS
#   S3 the same with a code_r2 stage-1 stall on a sample nd_kw_c finished: "code_r2 allowed: no"; C-G3 FAIL
#   G1 a g8_summary.tsv written with q = .104's exact printf formats (cert104/c104/kit/test_c104_local.sh, the header,
#      the case rows and the kill row) for a passing g8: C-G8 PASS; G2 the F2b row without its kit-fault row: C-G8 FAIL
# usage: kit/check_r5_c105.sh OUT_DIR SNAP_SUMS    (OUT_DIR must not exist; the only folder written)
set -u
T=${1:?outdir}; SS=${2:?SNAP_SUMS}
K=$(cd "$(dirname "$0")" && pwd -P)
[ -e "$T" ] && { echo "$T exists"; exit 5; }
case "$T" in REDACTED_PATH/cert105/?*) ;; *) echo "OUT_DIR must be under REDACTED_NAME/cert105"; exit 5 ;; esac
PY=REDACTED_PATH/venv/bin/python
SC=REDACTED_PATH/A/REDACTED_NAME_REDACTED_LABEL/pin_k10/tree_k10pin/cert_q/stall_check_q.py
fails=0
check() { if eval "$2"; then echo "PASS $1"; else echo "FAIL $1"; fails=$((fails + 1)); fi; }
mkdir -p $T/ok/stallgate $T/bad/stallgate || exit 3
$PY -I -B $SC --selftest > $T/selftest.out 2>&1; r=$?
check "S1 the pin's stall_check_q.py --selftest ($(tail -1 $T/selftest.out | cut -c1-60))" "[ $r = 0 ] && command grep -q 'selftest PASS' $T/selftest.out"
for d in ok bad; do
  for e in r2 c; do for k in 0 1 2; do
    printf 'V4 one sample eng %s q=0.102 L=24 R=35 8x8 seed 9412404 sample %s: block-event mismatches 0 of 64; invalid 0; total 9.0 s\n' $e $k > $T/$d/stallgate/st_${e}_$k.txt
  done; done
done
printf 'Current thread 0x1 (most recent call first):\n  File "/x/nd_kw_cskew3r.py", line 9 in nd_marginals\n  File "/x/fullcode_pw_r.py", line 99 in decode_pw\n' > $T/bad/stallgate/st_r2_0.txt
for d in ok bad; do $PY -I -B $SC $T/$d/stallgate 24 35 9412404 600 3 > $T/$d.out 2>&1; done
$PY -I -B $K/verdict_c105_v2.py C-G3 $T/g_ok 24 600 3 $T/ok > /dev/null 2>&1; v1=$?
$PY -I -B $K/verdict_c105_v2.py C-G3 $T/g_bad 24 600 3 $T/bad > /dev/null 2>&1; v2=$?
check "S2 all jobs done: STALL_GATE.txt by the pin's checker; C-G3 PASS ($(head -1 $T/g_ok/C-G3.txt 2>/dev/null | cut -c1-80))" "[ $v1 = 0 ] && tail -1 $T/ok/stallgate/STALL_GATE.txt | command grep -q 'code_r2 allowed: yes$'"
check "S3 a code_r2 stage-1 stall: 'code_r2 allowed: no'; C-G3 FAIL" "[ $v2 = 3 ] && tail -1 $T/bad/stallgate/STALL_GATE.txt | command grep -q 'code_r2 allowed: no$'"
g8() {  # g8 DIR F2B_KF_ROWS: the summary with test_c104_local.sh's printf formats (its l.106, l.154, l.193)
  mkdir -p $1
  printf '#snapshot\tsha256=%s\n' "$(sha256sum < $SS | cut -c1-64)" > $1/g8_summary.tsv
  printf '%s\texits=%s\tlines=%s\tstall=%s\tkf_rows=%s\tkf_files=%s\tstall_limit=%s\n' ok "0 0 0 0" 4 0 0 0 no >> $1/g8_summary.tsv
  for c in F1 F2 F2b; do
    kr=1; [ $c = F2b ] && kr=$2
    printf '%s\texits=%s\tlines=%s\tstall=%s\tkf_rows=%s\tkf_files=%s\tstall_limit=%s\n' $c "5 5 5 5" 0 0 $kr 1 no >> $1/g8_summary.tsv
  done
  printf '%s\texits=%s\tlines=%s\tstall=%s\tkf_rows=%s\tkf_files=%s\tstall_limit=%s\n' F3 "0 0 0 0" 4 3 0 0 yes >> $1/g8_summary.tsv
  printf 'kill\tsample_wd=%s\trerun_wd=%s\tjob_wd=%s\tstall=%s\tstall_want=1\tkf_rows=%s\tunits_left=%s\n' 1 1 1 1 0 0 >> $1/g8_summary.tsv
}
g8 $T/g8ok 1; g8 $T/g8bad 0
$PY -I -B $K/verdict_c105_v2.py C-G8 $T/g8v_ok $T/g8ok $SS > /dev/null 2>&1; w1=$?
$PY -I -B $K/verdict_c105_v2.py C-G8 $T/g8v_bad $T/g8bad $SS > /dev/null 2>&1; w2=$?
check "G1 q = .104's g8 printf forms, a passing g8: C-G8 PASS ($(head -1 $T/g8v_ok/C-G8.txt 2>/dev/null | cut -c1-70))" "[ $w1 = 0 ]"
check "G2 the F2b row without its kit-fault row: C-G8 FAIL" "[ $w2 = 3 ]"
echo "fails $fails"
[ $fails = 0 ] && echo "R5 CHECK PASS" || echo "R5 CHECK FAIL"
exit $fails
