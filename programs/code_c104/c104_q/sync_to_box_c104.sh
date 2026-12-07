#!/bin/bash
# Run on MAIN: first the launch gates on REDACTED_NAME's copy of the frozen q = .104 certificate package (c104_q/check_gates_v2.py FINAL
# PD --phase all: every run-scope gate by its FINAL sha256 and verdict line; the box-scope gates are checked on each box
# by its launcher), refusing to copy anything unless they pass (REG_q104 Sec. 8: the launcher refuses unless every entry
# has its PASS file; the box sync and the generator check the same list); then copy EXACTLY the registered box files of the
# FINAL ("box_files": key -> [main source, box path], all under its box_base) plus pw_s3_c104_FINAL.json, DESIGN_SHA256,
# the freeze package ots_freeze/ (with its OTS stamp) and the package dirs reg/, gates/ and pins/ (and gates_launch/ when
# the list names a post-freeze gate) to BOX; then verify every file on the box against the FINAL's sha256 list,
# DESIGN_SHA256 and ots_freeze/SHA256SUMS.  Writes only under box_base.  Exit 0 only if every check passes.  (The Stage 2
# s2_q/sync_to_box_s2.sh, code_s2, with the certificate's names.)
# usage: c104_q/sync_to_box_c104.sh BOX MAIN_PREREG_DIR
set -u
BOX=${1:?box}; PD=${2:?main prereg dir}
F=REDACTED_PATH/fleet
PY=REDACTED_PATH/venv/bin/python
H=$(cd "$(dirname "$0")" && pwd)
D=$PD/pw_s3_c104_FINAL.json
[ -f $D ] && [ -f $PD/DESIGN_SHA256 ] && [ -f $PD/ots_freeze/SHA256SUMS ] && [ -f $PD/ots_freeze/SHA256SUMS.ots ] || { echo "frozen design files or the OTS stamp missing on REDACTED_NAME"; exit 5; }
DSHA=$(cat $PD/DESIGN_SHA256)
[ "$(sha256sum $D | cut -d' ' -f1)" = "$DSHA" ] || { echo "local design does not match DESIGN_SHA256"; exit 5; }
(cd $PD && sha256sum -c --quiet ots_freeze/SHA256SUMS) || { echo "REDACTED_NAME's package does not match ots_freeze/SHA256SUMS"; exit 5; }
$PY -I -B $H/ots_check_c104.py $D $PD/ots_freeze/SHA256SUMS $PD/ots_freeze/SHA256SUMS.ots || { echo "no OTS stamp of the freeze"; exit 5; }
g=$($PY -I -B $H/check_gates_v2.py $D $PD --phase all 2>&1); grc=$?
echo "$g" | tail -n 1
[ $grc = 0 ] || { echo "$g" | command grep -v ': OK \|DEFERRED' | head -n 12; echo "launch gates FAIL on REDACTED_NAME's package: nothing copied to $BOX"; exit 7; }
BB=$($PY -I -c 'import json, sys; print(json.load(open(sys.argv[1]))["box_base"])' $D) || exit 4
case "$BB" in REDACTED_PATH/*) ;; *) echo "box_base $BB is not under REDACTED_PATH/"; exit 5 ;; esac
POST=$($PY -I -c 'import json, sys; print(sum(g["phase"] == "post" for g in json.load(open(sys.argv[1]))["launch_gates"]))' $D) || exit 4
LIST=$($PY -I - $D <<'PYEOF'
import json, sys
d = json.load(open(sys.argv[1]))
for k, (src, dst) in d["box_files"].items():
    assert dst.startswith(d["box_base"] + "/") and " " not in src + dst, dst
    print(src, dst, d["sha256"][k])
PYEOF
) || exit 4
[ -n "$LIST" ] || exit 4
SSH="ssh -F $F/ssh_config"
echo "$LIST" | while read -r src dst h; do
  [ "$(sha256sum "$src" | cut -d' ' -f1)" = "$h" ] || { echo "main source $src does not match the design"; exit 5; }
  rsync -a --mkpath -e "$SSH" "$src" "$BOX:$dst" < /dev/null || exit 3
done || exit 3
rsync -a --mkpath -e "$SSH" $D $PD/DESIGN_SHA256 "$BOX:$BB/prereg_c104/" < /dev/null || exit 3
for sub in ots_freeze reg gates pins; do
  rsync -a --mkpath -e "$SSH" $PD/$sub/ "$BOX:$BB/prereg_c104/$sub/" < /dev/null || exit 3
done
if [ "$POST" != 0 ]; then
  [ -f $PD/gates_launch/SHA256SUMS ] || { echo "the list names $POST post-freeze gate(s) but $PD/gates_launch/ is missing"; exit 5; }
  rsync -a --mkpath -e "$SSH" $PD/gates_launch/ "$BOX:$BB/prereg_c104/gates_launch/" < /dev/null || exit 3
fi
MAN=$( { echo "$LIST" | awk '{print $3 "  " $2}'; echo "$DSHA  $BB/prereg_c104/pw_s3_c104_FINAL.json"; } )
out=$(echo "$MAN" | $SSH "$BOX" "sha256sum -c --quiet - && echo ALL_OK; [ \"\$(cat $BB/prereg_c104/DESIGN_SHA256)\" = \"$DSHA\" ] && echo DSHA_OK; (cd $BB/prereg_c104 && sha256sum -c --quiet ots_freeze/SHA256SUMS && echo OTSF_OK); [ $POST = 0 ] || (cd $BB/prereg_c104/gates_launch && sha256sum -c --quiet SHA256SUMS && echo GLAUNCH_OK)" 2>&1)
echo "$out" | tail -4
for t in ALL_OK DSHA_OK OTSF_OK $([ "$POST" = 0 ] || echo GLAUNCH_OK); do echo "$out" | command grep -q $t || { echo "REMOTE MISMATCH on $BOX ($t missing)"; exit 6; }; done
echo "sync_to_box_c104 $BOX: $(echo "$MAN" | wc -l) files verified + ots_freeze; launch gates on REDACTED_NAME: OK"
