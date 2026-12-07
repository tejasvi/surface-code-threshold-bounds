#!/bin/bash
# developer 2 D1: replay the bad simulations of the given shards on BOX, a machine that produced none of them.
# usage: bash replay_on_box.sh BOX W SHARD [SHARD ...]      (only with the coordinator's OK for the box; 1 <= W <= 96)
# Refuses a shard that BOX produced (fleet/d1_boxes.txt). Syncs the frozen snapshot (sync_cert_to_box.sh: sha256 checked
# on the box), copies its src/*.py and replay_par.py to work/measurement_errors/replay/src and the shards' output files
# to .../replay/in, compares every sha256 with the local files, checks the summed qrun memory caps (capcheck_box.sh),
# runs replay_par.py under qrun (unit qec-replay, W cores, memory cap W x 3.74 GB peak x 1.5 + 20 GB: 559 GB at
# W = 96),
# waits for the unit (<= 50 min) and pulls the output to measurement_errors/analysis_d1/replay_BOX.out. Never deletes on the box.
set -euo pipefail
BOX=$1; W=$2; shift 2
[ "$W" -ge 1 ] && [ "$W" -le 96 ] || { echo "W must be 1..96"; exit 2; }
[ $# -ge 1 ] || { echo "no shards given"; exit 2; }
P=work/measurement_errors
F=$P/frozen/cert_d1_20261026T015018Z
FL=work/fleet
SSH="ssh -F $FL/ssh_config"
C=work/measurement_errors/cert
R=work/measurement_errors/replay
MEM=$(( (W * 561 + 99) / 100 + 20 ))
OUT=$P/analysis_d1/replay_$BOX.out
[ ! -e "$OUT" ] || { echo "$OUT exists"; exit 2; }
own=$(awk -v b="$BOX" '$1 == b {print $3}' "$FL/d1_boxes.txt")
files=(); remote=()
for B in "$@"; do
  [ "$B" != "$own" ] || { echo "$BOX produced shard $B: replay it elsewhere"; exit 3; }
  o=$P/cert_runs/shard$B/out_shard$B.jsonl
  { [ -f "$P/cert_runs/shard$B/done_shard$B.txt" ] && [ -f "$o" ]; } || { echo "shard $B incomplete"; exit 3; }
  files+=("$o"); remote+=("$R/in/out_shard$B.jsonl")
done
bash "$P/box/sync_cert_to_box.sh" "$BOX"
$SSH "$BOX" "test ! -e $R/replay.out && mkdir -p $R/src $R/in && cp $C/src/*.py $R/src/"
rsync -a -e "$SSH" "${files[@]}" "$BOX:$R/in/"
rsync -a -e "$SSH" "$P/src/replay_par.py" "$P/box/capcheck_box.sh" "$BOX:$R/src/"
lsum=$(sha256sum "$P/src/replay_par.py" "$F/src/certjoint.py" "$F/src/phwin.py" "${files[@]}" | awk '{print $1}')
rsum=$($SSH "$BOX" "sha256sum $R/src/replay_par.py $R/src/certjoint.py $R/src/phwin.py ${remote[*]}" | awk '{print $1}')
[ "$lsum" = "$rsum" ] || { echo "sha256 mismatch between local and remote replay inputs"; exit 4; }
$SSH "$BOX" "bash $R/src/capcheck_box.sh $MEM"
$SSH "$BOX" "QRUN_CORES=$W QRUN_MEM_GB=$MEM work/fleet/qrun.sh developer 2 replay 'cd $R && work/venv-node/bin/python -I -B src/replay_par.py $C/prereg.json $W ${remote[*]} > replay.out.part 2>&1; rc=\$?; mv replay.out.part replay.out; exit \$rc'"
for i in $(seq 1 150); do
  sleep 20
  a=$($SSH "$BOX" "systemctl is-active qec-replay; true" | tail -1)
  case "$a" in active|activating) ;; *) break ;; esac
done
case "$a" in active|activating) echo "qec-replay still $a on $BOX after 50 min; not pulling"; exit 5 ;; esac
$SSH "$BOX" "cat $R/replay.out" > "$OUT"
$SSH "$BOX" "tail -2 work/measurement_errors/replay.log" >> "$OUT"
tail -3 "$OUT"
