#!/bin/bash
# Run on MAIN (REDACTED_NAME, q = .105 kit; the margin study's m103_q/sync_to_box_m103.sh with the registration name REGN, c2 for
# the characterization or c105 for the certificate). First the launch gates on REDACTED_NAME's copy of the frozen package
# (c105_q/check_gates_v2.py FINAL PD --phase all: every run-scope gate by its FINAL sha256 and verdict line; box-scope
# gates are checked on each box by its launcher), refusing to copy anything unless they pass, and every main source of
# the box files at its FINAL sha256 (checked before the first push, so a mismatch pushes nothing). Then copy EXACTLY the
# registered box files of the FINAL ("box_files": key -> [main source, box path], all under its box_base) plus
# every top-level file of the package (pw_s3_<REGN>_FINAL.json, DESIGN_SHA256, the platform references), the freeze
# package ots_freeze/ (with its OTS stamp) and the package dirs reg/, gates/ and pins/ (and gates_launch/ when the list
# names a post-freeze gate) to BOX; then verify every file on the box
# against the FINAL's sha256 list, DESIGN_SHA256 and ots_freeze/SHA256SUMS. Writes only under box_base. Exit 0 only if
# every check passes.
# ssh and rsync go to the box's zonal internal DNS name REDACTED_HOST (the fleet ssh_config has
# no M4 entries; its Host * section applies), without a persistent control master.
# usage: c105_q/sync_to_box_c105.sh BOX MAIN_PREREG_DIR REGN ZONE
set -u
BOX=${1:?box}; PD=${2:?main prereg dir}; REGN=${3:?registration name}; ZONE=${4:?zone}
case "$REGN" in c2|c105|t105) ;; *) echo "REGN must be c2, c105 or t105 (test)"; exit 2 ;; esac
[[ "$ZONE" =~ ^REDACTED_REGION-[ab]$ ]] || { echo "zone $ZONE"; exit 2; }
RH=REDACTED_HOST
F=${C105_FLEET:-REDACTED_PATH/fleet}
PY=REDACTED_PATH/venv/bin/python
H=$(cd "$(dirname "$0")" && pwd)
D=$PD/pw_s3_${REGN}_FINAL.json
[ -f $D ] && [ -f $PD/DESIGN_SHA256 ] && [ -f $PD/ots_freeze/SHA256SUMS ] && [ -f $PD/ots_freeze/SHA256SUMS.ots ] || { echo "frozen design files or the OTS stamp missing on REDACTED_NAME"; exit 5; }
DSHA=$(cat $PD/DESIGN_SHA256)
[ "$(sha256sum $D | cut -d' ' -f1)" = "$DSHA" ] || { echo "local design does not match DESIGN_SHA256"; exit 5; }
(cd $PD && sha256sum -c --quiet ots_freeze/SHA256SUMS) || { echo "REDACTED_NAME's package does not match ots_freeze/SHA256SUMS"; exit 5; }
$PY -I -B $H/ots_check_c105.py $D $PD/ots_freeze/SHA256SUMS $PD/ots_freeze/SHA256SUMS.ots || { echo "no OTS stamp of the freeze"; exit 5; }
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
SSH="ssh -F $F/ssh_config -o ControlMaster=no -o ControlPath=none"   # no master left behind in a guarded job
bad=$(echo "$LIST" | while read -r src dst h; do [ "$(sha256sum < "$src" | cut -d' ' -f1)" = "$h" ] || echo "$src"; done)
[ -z "$bad" ] || { echo "main source(s) do not match the design, nothing pushed: $(echo $bad | cut -c1-300)"; exit 5; }
echo "$LIST" | while read -r src dst h; do
  rsync -a --mkpath -e "$SSH" "$src" "$RH:$dst" < /dev/null || exit 3
done || exit 3
TOP=$(find "$PD" -maxdepth 1 -type f | sort)               # the FINAL, DESIGN_SHA256 and the platform references
[ -n "$TOP" ] || exit 4
rsync -a --mkpath -e "$SSH" $TOP "$RH:$BB/prereg_$REGN/" < /dev/null || exit 3
for sub in ots_freeze reg gates pins; do
  rsync -a --mkpath -e "$SSH" $PD/$sub/ "$RH:$BB/prereg_$REGN/$sub/" < /dev/null || exit 3
done
if [ "$POST" != 0 ]; then
  [ -f $PD/gates_launch/SHA256SUMS ] || { echo "the list names $POST post-freeze gate(s) but $PD/gates_launch/ is missing"; exit 5; }
  rsync -a --mkpath -e "$SSH" $PD/gates_launch/ "$RH:$BB/prereg_$REGN/gates_launch/" < /dev/null || exit 3
fi
MAN=$( { echo "$LIST" | awk '{print $3 "  " $2}'; echo "$DSHA  $BB/prereg_$REGN/pw_s3_${REGN}_FINAL.json"; } )
out=$(echo "$MAN" | $SSH "$RH" "sha256sum -c --quiet - && echo ALL_OK; [ \"\$(cat $BB/prereg_$REGN/DESIGN_SHA256)\" = \"$DSHA\" ] && echo DSHA_OK; (cd $BB/prereg_$REGN && sha256sum -c --quiet ots_freeze/SHA256SUMS && echo OTSF_OK); [ $POST = 0 ] || (cd $BB/prereg_$REGN/gates_launch && sha256sum -c --quiet SHA256SUMS && echo GLAUNCH_OK)" 2>&1)
echo "$out" | tail -4
for t in ALL_OK DSHA_OK OTSF_OK $([ "$POST" = 0 ] || echo GLAUNCH_OK); do echo "$out" | command grep -q $t || { echo "REMOTE MISMATCH on $BOX ($t missing)"; exit 6; }; done
echo "sync_to_box_c105 $BOX ($REGN): $(echo "$MAN" | wc -l) files verified + ots_freeze; launch gates on REDACTED_NAME: OK"
