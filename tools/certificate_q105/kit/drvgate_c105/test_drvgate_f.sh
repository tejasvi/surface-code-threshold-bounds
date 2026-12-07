#!/bin/bash
# test_drvgate_f.sh (REDACTED_NAME desk, written by successor REDACTED_NAME): host00 dry test of the frames driver gate (R4), no box:
#   D1 a REAL run of kit/drvgate_c105/drv_gate_f.sh in host00 mode at (8, 11) on the final pin tree_k10pin (s1drv/s1drv.py,
#      K 3 and K 1 for the seven job kinds, the resume pair): exit 0; DRV_GATE.txt's last line PASS with equivalence 21/21
#      and resume 2/2
#   D2 that DRV_GATE.txt fed to kit/verdict_c105_v2.py: C-G1 PASS and C-G2 PASS (the round trip)
#   D3 a planted K 1 record that differs (one per_target flag flipped): drv_check_f.py FAIL (equivalence 20/21); C-G1 FAIL
#   D4 a planted resume file of 2 records: drv_check_f.py FAIL; C-G2 FAIL
#   D5 the box form's DRV_DRY job list in a fake box base: 16 s1drv commands (TREE ".", seeds 9480000000 + 1000 x i, K 3
#      and K 1) and the resume pair
# usage: kit/drvgate_c105/test_drvgate_f.sh OUT_DIR   (OUT_DIR must not exist; the only folder written)
set -u
T=${1:?outdir}
D=$(cd "$(dirname "$0")" && pwd -P)
[ -e "$T" ] && { echo "$T exists"; exit 5; }
case "$T" in REDACTED_PATH/cert105/?*) ;; *) echo "OUT_DIR must be under REDACTED_NAME/cert105"; exit 5 ;; esac
PY=REDACTED_PATH/venv/bin/python
TREE=REDACTED_PATH/A/REDACTED_NAME_REDACTED_LABEL/pin_k10/tree_k10pin
V=$D/../verdict_c105_v2.py
fails=0
check() { if eval "$2"; then echo "PASS $1"; else echo "FAIL $1"; fails=$((fails + 1)); fi; }
mkdir -p $T || exit 3
DRV_LOCAL_TREE=$TREE bash $D/drv_gate_f.sh 8 11 $T/runc/drvgate > $T/d1.out 2>&1; rc=$?
last=$(tail -1 $T/runc/drvgate/DRV_GATE.txt 2>/dev/null)
check "D1 real host00 run at (8, 11) on tree_k10pin: exit 0, PASS, equivalence 21/21, resume 2/2 ($(echo "$last" | cut -c1-110))" "[ $rc = 0 ] && echo \"\$last\" | command grep -q 'kind frames: equivalence 21/21, resume 2/2, .*: PASS$'"
$PY -I -B $V C-G1 $T/g_ok 8 $T/runc > /dev/null 2>&1; r1=$?
$PY -I -B $V C-G2 $T/g_ok 8 $T/runc > /dev/null 2>&1; r2=$?
check "D2 round trip: C-G1 PASS and C-G2 PASS ($(head -1 $T/g_ok/C-G1.txt 2>/dev/null | cut -c1-100))" "[ $r1 = 0 ] && [ $r2 = 0 ]"
for b in bad1 bad2; do
  mkdir -p $T/$b/drvgate
  for f in $T/runc/drvgate/*.jsonl; do cp "$f" $T/$b/drvgate/; done
done
$PY -I -c 'import json, sys
p = sys.argv[1]; rs = [json.loads(l) for l in open(p)]
rs[1]["per_target"][0]["flag"] = not rs[1]["per_target"][0]["flag"]
open(p, "w").write("".join(json.dumps(r) + "\n" for r in rs))' $T/bad1/drvgate/k1_L-full.jsonl
head -2 $T/runc/drvgate/rsB.jsonl > $T/bad2/drvgate/rsB.jsonl
$PY -I -B $D/drv_check_f.py $T/bad1/drvgate 0.105 8 11 code_r2 > $T/d3.out 2>&1; c1=$?
$PY -I -B $V C-G1 $T/g_bad1 8 $T/bad1 > /dev/null 2>&1; v1=$?
check "D3 a differing K 1 record: drv_check FAIL (equivalence 20/21), C-G1 FAIL" "[ $c1 = 3 ] && tail -1 $T/bad1/drvgate/DRV_GATE.txt | command grep -q 'equivalence 20/21, .*: FAIL$' && [ $v1 = 3 ]"
$PY -I -B $D/drv_check_f.py $T/bad2/drvgate 0.105 8 11 code_r2 > $T/d4.out 2>&1; c2=$?
$PY -I -B $V C-G2 $T/g_bad2 8 $T/bad2 > /dev/null 2>&1; v2=$?
check "D4 a resume file of 2 records: drv_check FAIL, C-G2 FAIL" "[ $c2 = 3 ] && [ $v2 = 3 ]"
mkdir -p $T/fakebase/prereg_c105 && echo '{"q": 0.105}' > $T/fakebase/prereg_c105/pw_s3_c105_FINAL.json
(cd $T/fakebase && DRV_DRY=1 bash $D/drv_gate_f.sh 650 974) > $T/d5.out 2>&1; rd=$?
check "D5 box-form dry list: 16 s1drv commands on TREE '.', seeds 9480000000..9480006000, K 3 and K 1, and the resume pair" "[ $rd = 0 ] && [ \$(command grep -c ' s1drv/s1drv.py \. [31] 0.105 650 974 974 975 ' $T/d5.out) = 16 ] && command grep -q ' 3 9480006000 drvgate/k3_R-union.jsonl - code_r2$' $T/d5.out && command grep -q '^rsB .* 1 9480100000 drvgate/rsB.jsonl - code_r2$' $T/d5.out"
echo "fails $fails"
[ $fails = 0 ] && echo "DRVGATE F TEST PASS" || echo "DRVGATE F TEST FAIL"
exit $fails
