#!/bin/bash
# gate_session_c104.sh: start, check and launch ONE role of the q = .104 certificate's gate session at its registered
# point on ONE stopped box (only on REDACTED_NAME's GO; B1d box rules; ops helper run from MAIN).  Stage 2's
# gatekit/gate_session_s2.sh (code_s2) for the certificate (REG_q104 Sec. 8: C-G6@L, C-V1K3@L, C-V1F@L and C-V6@L); the
# gate kit (KITDIR, made by gatekit/mk_gate_kit_c104.sh) carries the point in its GATE.env (GATE_L, GATE_S0: a block
# listed in the certificate's seed audit).  The box scratch dir is gate_c104_<L>_<ROLE> (so a box that held Stage 2's
# gate_s2_<L>_<ROLE> can be used), the unit qec-REDACTED_NAME-gc<ROLE>, and HALT_H defaults to 4.  In order:
#  1. qec-halt-epoch = launch + HALT_H hours (date -u -d in this command), add-metadata, read back (GD/halt_<BOX>.txt);
#  2. gcloud start; wait for ssh;
#  3. boot check (GD/boot_<BOX>.txt): metadata name = BOX, halt read back, the boot script's shutdown armed at most
#     10 min before the halt (else re-armed by hand after the name check), free REDACTED_PATH >= 20 GiB, no qec unit,
#     no scratch dir REDACTED_PATH/gate_c104_<L>_<ROLE>;
#  4. the gate kit tar -> BOX scratch dir, tar sha checked, extracted, its SHA256SUMS checked, the tree's and btree's
#     libpmp.so and libndkw_skew3r.so loaded once with the box venv (ctypes.CDLL);
#  5. launch: unit qec-REDACTED_NAME-gc<ROLE> (qrun 2 cores / 12 GB) running coreh_guard_v2 --run (cap CAP core-h) around
#     drive_gc104.sh ROLE; its job scopes are qec-REDACTED_NAME-gc-g<ROLE>-*, each with its MemoryMax (psched_ff.py first fit
#     under GATE_CAP; it refuses unless GATE_CAP + 120 GiB <= MemTotal).
# The zone comes from the q = .102 box table (cert102/ops/c102_boxes.txt).
# usage: gatekit/gate_session_c104.sh BOX ROLE KITDIR GD CAP [HALT_H=4]     (GD: the session's record dir on REDACTED_NAME)
set -u
BOX=${1:?box}; ROLE=${2:?role}; KD=${3:?kit dir}; GD=${4:?record dir}; CAP=${5:?cap}; HH=${6:-4}
case "$ROLE" in A|B|C|BC|AC) ;; *) echo "role A, B, C, BC or AC"; exit 2 ;; esac
F=REDACTED_PATH/fleet
TAB=REDACTED_PATH/cert102/ops/c102_boxes.txt
SSH="ssh -F $F/ssh_config -o ConnectTimeout=20"
say() { echo "$(date -u +%H:%M:%SZ) $*"; }
TAR=$KD.tar
[ -s "$TAR" ] && [ -s "$KD/SHA256SUMS" ] && [ -s "$KD/GATE.env" ] || { echo "kit tar, SHA256SUMS or GATE.env missing"; exit 2; }
GL=$(awk -F= '$1 == "GATE_L" {print $2}' "$KD/GATE.env")
[[ "$GL" =~ ^[0-9]+$ ]] || { echo "GATE_L not read from $KD/GATE.env"; exit 2; }
D=REDACTED_PATH/gate_c104_${GL}_$ROLE
TS=$(sha256sum < "$TAR" | cut -d' ' -f1)
mkdir -p "$GD" || exit 2
[ "$(awk -v n="$BOX" '!/^#/ && NF && $1 == n' $TAB | wc -l)" = 1 ] || { echo "$BOX: not one table line"; exit 2; }
ZONE=$(awk -v n="$BOX" '$1 == n {print $2}' $TAB)
st=$(timeout 60 gcloud compute instances describe "$BOX" --zone "$ZONE" --format='value(status)' < /dev/null 2>/dev/null)
[ "$st" = TERMINATED ] || { echo "$BOX is $st, not TERMINATED"; exit 3; }
# 1. halt
E=$(date -u -d "+$HH hours" +%s); L0=$((E - 3600 * HH))
timeout 120 gcloud compute instances add-metadata "$BOX" --zone "$ZONE" --metadata qec-halt-epoch=$E < /dev/null > /dev/null 2>&1
got=$(timeout 60 gcloud compute instances describe "$BOX" --zone "$ZONE" --format='value(metadata.items.qec-halt-epoch)' < /dev/null 2>/dev/null)
echo "$BOX $ZONE status $st qec-halt-epoch=$E ($(date -u -d @$E +%FT%TZ) = launch $(date -u -d @$L0 +%FT%TZ) + $HH h) read back '$got'" > "$GD/halt_$BOX.txt"
[ "$got" = "$E" ] || { cat "$GD/halt_$BOX.txt"; echo "halt read back FAIL: box not started"; exit 6; }
say "halt $(date -u -d @$E +%FT%TZ) set and read back"
# 2. start
r=$(timeout 300 gcloud compute instances start "$BOX" --zone "$ZONE" < /dev/null 2>&1 | tail -1 | cut -c1-200)
say "start: $r"
ok=
for i in $(seq 1 24); do
  n=$(timeout 30 $SSH "$BOX" 'curl -s -H "Metadata-Flavor: REDACTED_VENDOR" REDACTED_METADATA_URL' < /dev/null 2>/dev/null | tail -1)
  [ -n "$n" ] && { ok=1; break; }
  sleep 5
done
[ -n "$ok" ] || { say "no ssh after start: stop the box by hand (gatekit/gate_finish_c104.sh)"; exit 7; }
# 3. boot check
rc='n=$(curl -s -H "Metadata-Flavor: REDACTED_VENDOR" REDACTED_METADATA_URL); h=$(curl -s -H "Metadata-Flavor: REDACTED_VENDOR" REDACTED_METADATA_URL); s=$(sudo awk -F= "/^USEC=/{print int(\$2/1000000)}" /run/systemd/shutdown/scheduled 2>/dev/null); echo "$n name=$n halt_md=$h shutdown_at=$s nproc=$(nproc) memG=$(free -g | awk "/^Mem:/{print \$2}") free_shm=$(df --output=avail -B1 REDACTED_PATH | tail -1 | tr -d " ") units=$(systemctl list-units "qec-*" --no-legend | wc -l) gate_dir=$([ -e '"$D"' ] && echo exists || echo absent)"'
for i in 1 2 3 4 5 6; do
  b=$(timeout 60 $SSH "$BOX" "$rc" < /dev/null 2>&1 | tail -1)
  sa=$(echo "$b" | awk '{for (i = 1; i <= NF; i++) if ($i ~ /^shutdown_at=/) {sub("shutdown_at=", "", $i); print $i}}')
  [ -n "$sa" ] && break
  sleep 10
done
echo "$b" > "$GD/boot_$BOX.txt"
v() { echo "$b" | awk -v k="$1=" '{for (i = 1; i <= NF; i++) if (index($i, k) == 1) {print substr($i, length(k) + 1)}}'; }
[ "$(v name)" = "$BOX" ] && [ "$(v halt_md)" = "$E" ] || { say "boot check FAIL: $b"; exit 6; }
[ "$(v units)" = 0 ] && [ "$(v gate_dir)" = absent ] && [ "$(v free_shm)" -ge 21474836480 ] || { say "boot check FAIL: $b"; exit 6; }
if [ -z "$(v shutdown_at)" ] || [ $((E - $(v shutdown_at))) -lt 0 ] || [ $((E - $(v shutdown_at))) -gt 600 ]; then
  m=$(( (E - $(date -u +%s)) / 60 ))
  rr=$(timeout 60 $SSH "$BOX" "n=\$(curl -s -H 'Metadata-Flavor: REDACTED_VENDOR' REDACTED_METADATA_URL); if [ \"\$n\" = $BOX ]; then sudo shutdown -h +$m 'REDACTED_NAME s2 gate session halt' > /dev/null 2>&1 && echo re-armed +$m min; else echo name check failed: \$n; fi" < /dev/null 2>&1 | tail -1)
  echo "re-arm: $rr" >> "$GD/boot_$BOX.txt"
  say "shutdown re-armed by hand: $rr"
  case "$rr" in re-armed*) ;; *) say "re-arm FAIL"; exit 6 ;; esac
fi
say "boot check OK: $b"
# 4. kit
timeout 300 rsync -a --mkpath -e "$SSH" "$TAR" "$BOX:$D/kit.tar" < /dev/null || { say "push failed"; exit 3; }
chk=$(timeout 180 $SSH "$BOX" "cd $D && [ \"\$(sha256sum < kit.tar | cut -d' ' -f1)\" = $TS ] && echo TAR_OK && mkdir kit && tar xf kit.tar -C kit && cd kit && sha256sum -c --quiet SHA256SUMS && echo SUMS_OK && REDACTED_PATH/venv-box/bin/python -I -c 'import ctypes, sys; [ctypes.CDLL(p) for p in sys.argv[1:]]; print(\"CDLL_OK\")' $D/kit/tree/libpmp.so $D/kit/tree/libndkw_skew3r.so $D/kit/btree/libpmp.so $D/kit/btree/libndkw_skew3r.so" < /dev/null 2>&1)
echo "$chk" > "$GD/kitcheck_$BOX.txt"
echo "$chk" | command grep -q CDLL_OK || { say "kit checks failed: $(echo "$chk" | tail -2 | tr '\n' ' ')"; exit 3; }
say "kit tar $(echo $TS | cut -c1-16) pushed, SHA256SUMS $(sha256sum < "$KD/SHA256SUMS" | cut -c1-16) checked on the box, libraries load"
# 5. launch
l=$(timeout 120 $SSH "$BOX" "QRUN_CORES=2 QRUN_MEM_GB=12 $F/qrun.sh REDACTED_NAME gc$ROLE 'REDACTED_PATH/venv-box/bin/python -I $D/kit/coreh_guard_v2.py $D/guard.log $CAP --every 60 --run -- bash $D/kit/drive_gc104.sh $ROLE $D/run' && sleep 5 && systemctl is-active qec-REDACTED_NAME-gc$ROLE" < /dev/null 2>&1 | tail -1)
say "launch: unit qec-REDACTED_NAME-gc$ROLE $l (point L $GL, role $ROLE, cap $CAP core-h, scratch $D)"
