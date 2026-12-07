#!/bin/bash
# gate_finish_c104.sh: status, pull and stop of one role of the q = .104 certificate's gate session (ops helper run from
# MAIN; Stage 2's gatekit/gate_finish_s2.sh, code_s2, with the certificate's names).  The pilot's fixed v2 gatekit/gate_finish_p104.sh (cert104/p104/v2/gatekit, the fix carried to Stage 2 on
# REDACTED_NAME's word): the status read prints exactly four lines (the summary listing joined onto one line, as q = .103's), so
# the unit state is never dropped once GATE_SUMMARY.txt exists (the pilot's v1 printed five lines there and "tail -4" lost
# the systemctl is-active line, which the finish guard reads), and an unreadable unit state never finishes.  For the
# certificate the box scratch dir is gate_c104_<L>_<ROLE> (gatekit/gate_session_c104.sh).
#   status: unit state of qec-REDACTED_NAME-gc<ROLE>, GATE_SUMMARY.txt present, the job scope count, the guard's last line;
#   finish: only when the unit is inactive (or with --force, which stops the unit first): pull BOX:gate_c104_<L>_<ROLE>/run/
#           and guard.log and the qrun log gc<ROLE>.log to GD/run_<ROLE>_<BOX>/, then stop BOX and read back
#           TERMINATED; prints the pulled GATE_SUMMARY.txt.
# usage: gatekit/gate_finish_c104.sh status|finish|--force BOX ROLE L GD
set -u
MODE=${1:?mode}; BOX=${2:?box}; ROLE=${3:?role}; GL=${4:?L}; GD=${5:?record dir}
F=REDACTED_PATH/fleet
TAB=REDACTED_PATH/cert102/ops/c102_boxes.txt
SSH="ssh -F $F/ssh_config -o ConnectTimeout=20"
[[ "$GL" =~ ^[0-9]+$ ]] || { echo "L must be a number"; exit 2; }
D=REDACTED_PATH/gate_c104_${GL}_$ROLE
ZONE=$(awk -v n="$BOX" '!/^#/ && $1 == n {print $2}' $TAB)
[ -n "$ZONE" ] || { echo "$BOX: no table line"; exit 2; }
case "$ROLE" in A|B|C|BC|AC) ;; *) echo "role A, B, C, BC or AC"; exit 2 ;; esac
say() { echo "$(date -u +%H:%M:%SZ) $*"; }
s=$(timeout 60 $SSH "$BOX" "systemctl is-active qec-REDACTED_NAME-gc$ROLE; ls $D/run/GATE_SUMMARY.txt 2>/dev/null | tr '\n' ' '; echo; systemctl list-units 'qec-REDACTED_NAME-gc-*' --no-legend | wc -l; tail -1 $D/guard.log 2>/dev/null | cut -c1-160" < /dev/null 2>&1 | tail -4 | tr '\n' '|')
say "unit|summary|scopes|guard: $s"
[ "$MODE" = status ] && exit 0
A=$(echo "$s" | cut -d'|' -f1)
case "$A" in active|activating|inactive|failed) ;; *) say "unit state unreadable ('$A'): not finishing"; exit 4 ;; esac
if [ "$A" = active ] || [ "$A" = activating ]; then
  [ "$MODE" = --force ] || { say "unit still $A: not finishing"; exit 4; }
  timeout 120 $SSH "$BOX" "sudo systemctl stop qec-REDACTED_NAME-gc$ROLE" < /dev/null; say "unit stopped (--force)"
fi
P=$GD/run_${ROLE}_$BOX
[ ! -e "$P" ] || { say "$P exists: not pulling over it"; exit 5; }
mkdir -p "$P" || exit 3
timeout 900 rsync -a -e "$SSH" "$BOX:$D/run/" "$P/run/" < /dev/null || say "pull rc=$?"
timeout 300 rsync -a -e "$SSH" "$BOX:$D/guard.log" "$BOX:REDACTED_PATH/gc$ROLE.log" "$P/" < /dev/null || say "pull rc=$?"
r=$(timeout 300 gcloud compute instances stop "$BOX" --zone "$ZONE" < /dev/null 2>&1 | tail -1 | cut -c1-160)
st=$(timeout 60 gcloud compute instances describe "$BOX" --zone "$ZONE" --format='value(status)' < /dev/null 2>/dev/null)
say "stop: $r; status $st"
cat "$P/run/GATE_SUMMARY.txt" 2>/dev/null || say "no GATE_SUMMARY.txt pulled"
