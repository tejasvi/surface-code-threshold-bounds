#!/bin/bash
# Run on MAIN: copy EXACTLY the registered box files of the frozen q = .102 registration (registration "box_files":
# key -> [main source, box path], all under the registration's box_base) plus the registration, FINAL_SHA256,
# ots_final/ and, once it exists, the launch-gate package gates/ to BOX; then verify every file on the box against the
# registration's sha256 list, FINAL_SHA256, ots_final/SHA256SUMS and gates/SHA256SUMS.  Writes only under box_base.
# Exit 0 only if every file matches.  usage: cert_q/sync_to_box_q.sh BOX MAIN_PREREG_DIR
set -u
BOX=${1:?box}; PD=${2:?main prereg dir}
F=REDACTED_PATH/fleet
PY=REDACTED_PATH/venv/bin/python
REG=$PD/pw_s3_q103_FINAL.json
[ -f $REG ] && [ -f $PD/FINAL_SHA256 ] && [ -f $PD/ots_final/SHA256SUMS ] || { echo "frozen registration files missing on REDACTED_NAME"; exit 5; }
FSHA=$(cat $PD/FINAL_SHA256)
[ "$(sha256sum $REG | cut -d' ' -f1)" = "$FSHA" ] || { echo "local registration does not match FINAL_SHA256"; exit 5; }
BB=$($PY -I -c 'import json, sys; print(json.load(open(sys.argv[1]))["box_base"])' $REG) || exit 4
case "$BB" in REDACTED_PATH/*) ;; *) echo "box_base $BB is not under REDACTED_PATH/"; exit 5 ;; esac
LIST=$($PY -I - $REG <<'PYEOF'
import json, sys
reg = json.load(open(sys.argv[1]))
for k, (src, dst) in reg["box_files"].items():
    assert dst.startswith(reg["box_base"] + "/") and " " not in src + dst, dst
    print(src, dst, reg["sha256"][k])
PYEOF
) || exit 4
[ -n "$LIST" ] || exit 4
SSH="ssh -F $F/ssh_config"
echo "$LIST" | while read -r src dst h; do
  [ "$(sha256sum "$src" | cut -d' ' -f1)" = "$h" ] || { echo "main source $src does not match the registration"; exit 5; }
  rsync -a --mkpath -e "$SSH" "$src" "$BOX:$dst" < /dev/null || exit 3
done || exit 3
rsync -a --mkpath -e "$SSH" $REG $PD/FINAL_SHA256 "$BOX:$BB/prereg_q103/" < /dev/null || exit 3
rsync -a --mkpath -e "$SSH" $PD/ots_final/ "$BOX:$BB/prereg_q103/ots_final/" < /dev/null || exit 3
GATES=""
if [ -d $PD/gates ]; then
  rsync -a --mkpath -e "$SSH" $PD/gates/ "$BOX:$BB/prereg_q103/gates/" < /dev/null || exit 3
  GATES="(cd $BB/prereg_q103/gates && sha256sum -c --quiet SHA256SUMS && echo GATES_OK);"
fi
MAN=$( { echo "$LIST" | awk '{print $3 "  " $2}'; echo "$FSHA  $BB/prereg_q103/pw_s3_q103_FINAL.json"; } )
out=$(echo "$MAN" | $SSH "$BOX" "sha256sum -c --quiet - && echo ALL_OK; [ \"\$(cat $BB/prereg_q103/FINAL_SHA256)\" = \"$FSHA\" ] && echo FSHA_OK; (cd $BB/prereg_q103 && sha256sum -c --quiet ots_final/SHA256SUMS && echo OTSF_OK); $GATES" 2>&1)
echo "$out" | tail -6
for t in ALL_OK FSHA_OK OTSF_OK; do echo "$out" | command grep -q $t || { echo "REMOTE MISMATCH on $BOX ($t missing)"; exit 6; }; done
[ -z "$GATES" ] || echo "$out" | command grep -q GATES_OK || { echo "REMOTE GATES MISMATCH on $BOX"; exit 6; }
echo "sync_to_box_q $BOX: $(echo "$MAN" | wc -l) files verified + ots_final$( [ -n "$GATES" ] && echo ' + gates')"
