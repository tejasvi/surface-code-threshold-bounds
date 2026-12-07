#!/bin/bash
# mk_replay_kit_c105.sh (REDACTED_NAME desk, written by successor REDACTED_NAME; REDACTED_NAME's word 2026-12-01): build the q = .105 replay kit
# (kit R; REG fill #3 Sec. 7 l.548-551) into OUT (must not exist), then OUT.tar:
#   snap/  = the certificate snapshot REDACTED_NAME/cert105/code_c105 (its SHA256SUMS pinned below, checked file by file; the FINAL's
#            box_files are exactly its files, so snap is the run's box base), with s1drv/s1drv.py and s1drv/s1replay.py at
#            the REG's shas (l.251);
#   in/    = the chunk files named in LIST, copied from RESDIR, each checked against RESDIR's SUMS file and its LIST line;
#   REPLAY_LIST.txt = LIST (lines NAME CHUNK S KIND WHY SHA256; NAME rp_<KIND>_c<chunk>_s<S>, one line per draw);
#   rp105/ = box_rp105.sh and kit/gs105/runjobs_gs105.sh (pinned); coreh_guard_v2.py (pinned).
# Then OUT/SHA256SUMS over every file but itself, and the tar. Refuses symlinks, a LIST line whose fields do not agree, and
# any pin mismatch.
# usage: mk_replay_kit_c105.sh OUT LIST RESDIR SUMS
set -u
O=${1:?out}; LIST=${2:?list}; RES=${3:?resdir}; SUMS=${4:?sums}
S=REDACTED_PATH; MB=$S/REDACTED_NAME/cert105
H=$(cd "$(dirname "$0")" && pwd -P)
SNAP=$MB/code_c105; SNAP_SUMS=REDACTED_SHA
DRV=REDACTED_SHA256; RPL=REDACTED_SHA256
RJ=$MB/kit/gs105/runjobs_gs105.sh; RJ_SHA=REDACTED_SHA
G=REDACTED_PATH/cc50/rung3/shared_tools/coreh_guard_v2_20261023T0655Z/coreh_guard_v2.py; G_SHA=c2217ca1
[ ! -e "$O" ] && [ ! -e "$O.tar" ] || { echo "$O or $O.tar exists"; exit 3; }
[ -f "$LIST" ] && [ -d "$RES" ] && [ -f "$SUMS" ] || { echo "LIST, RESDIR or SUMS missing"; exit 2; }
[ "$(sha256sum < $SNAP/SHA256SUMS | cut -c1-16)" = $SNAP_SUMS ] && [ "$(sha256sum < $RJ | cut -c1-8)" = $RJ_SHA ] &&
  [ "$(sha256sum < $G | cut -c1-8)" = $G_SHA ] || { echo "a pinned manifest or file differs"; exit 3; }
[ "$(sha256sum < $SNAP/s1drv/s1drv.py | cut -d' ' -f1)" = $DRV ] && [ "$(sha256sum < $SNAP/s1drv/s1replay.py | cut -d' ' -f1)" = $RPL ] ||
  { echo "the snapshot's s1drv.py or s1replay.py is not the REG's"; exit 3; }
for d in $SNAP $H; do [ "$(find "$d" -type l | wc -l)" = 0 ] || { echo "symlink in $d"; exit 3; }; done
bad=$(awk 'NF {
    split($1, a, "_"); k = a[2]; c = substr(a[3], 2); s = substr(a[4], 2)
    if (NF != 6 || $1 !~ /^rp_(bulk|L|R)_c[0-9]+_s[0-9]+$/ || $2 != "c105_" k "_c" c ".jsonl" || $3 != s || $4 != k ||
        $5 !~ /^(bad|spot):/ || $6 !~ /^[0-9a-f]+$/ || length($6) != 64 || ($1 in seen)) print NR
    seen[$1] = 1 }' "$LIST")
[ -z "$bad" ] && [ "$(awk 'NF' "$LIST" | wc -l)" -ge 1 ] || { echo "LIST lines refused: $(echo $bad)"; exit 3; }
mkdir -p "$O/in" "$O/rp105" && cp -r "$SNAP" "$O/snap" || exit 3
(cd "$O/snap" && sha256sum -c --quiet SHA256SUMS) || { echo "snapshot copy check failed"; exit 3; }
while read -r nm ck s k why sh; do
  [ -n "$nm" ] || continue
  want=$(awk -v n="$ck" '{f = $2; sub(/^\*/, "", f)} f == n {print $1; exit}' "$SUMS")
  [ -n "$want" ] && [ "$want" = "$sh" ] || { echo "$ck: LIST sha256 is not the SUMS entry"; exit 3; }
  [ -f "$RES/$ck" ] && [ ! -L "$RES/$ck" ] && [ "$(sha256sum < "$RES/$ck" | cut -d' ' -f1)" = "$sh" ] || { echo "$RES/$ck differs from its SUMS entry"; exit 3; }
  [ -e "$O/in/$ck" ] || cp "$RES/$ck" "$O/in/" || exit 3
done < "$LIST"
cp "$LIST" "$O/REPLAY_LIST.txt" && cp "$H/box_rp105.sh" "$RJ" "$O/rp105/" && cp "$G" "$O/" || exit 3
( cd "$O" && find . -type f ! -path ./SHA256SUMS | sed 's|^\./||' | LC_ALL=C sort | xargs sha256sum > SHA256SUMS ) || exit 3
tar cf "$O.tar" -C "$O" . || exit 3
echo "replay kit $O: $(wc -l < "$O/SHA256SUMS") files ($(ls "$O/in" | wc -l) chunk files, $(awk 'NF' "$O/REPLAY_LIST.txt" | wc -l) draws), SHA256SUMS $(sha256sum < "$O/SHA256SUMS" | cut -c1-16), tar $(sha256sum < "$O.tar" | cut -c1-16) ($(du -sh "$O.tar" | cut -f1)); box_rp105.sh $(sha256sum < "$H/box_rp105.sh" | cut -c1-8)"
