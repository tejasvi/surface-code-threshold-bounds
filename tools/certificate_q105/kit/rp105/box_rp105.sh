#!/bin/bash
# box_rp105.sh (REDACTED_NAME desk, written by successor REDACTED_NAME; REDACTED_NAME's word 2026-12-01): the box side of the q = .105 replay
# session (REG fill #3 Sec. 7, l.548-551: bad samples and one spot sample per frame kind replayed through the joint
# driver's replay entry on a second box). One ROLE, replay, from the replay kit KIT = this script's ../ (built by
# kit/rp105/mk_replay_kit_c105.sh): KIT/snap (the certificate snapshot code_c105 = the run's box base, with
# s1drv/s1replay.py), KIT/in/ (the chunk files), KIT/REPLAY_LIST.txt (lines NAME CHUNK S KIND WHY SHA256), KIT/rp105/
# (this script and runjobs_gs105.sh). KIT/SHA256SUMS is checked first (KIT_OK), then KIT/snap against its own SHA256SUMS
# and each listed chunk file against its line's sha256.
# Each listed draw is one job in the run's job form: cwd KIT/snap, "PY -I -B s1drv/s1replay.py . 3 KIT/in/CHUNK S code_r2"
# (TREE ".", K 3 = the FINAL's threads, the FINAL's engine), PY = the box venv as sched_c105.py chooses it, in its own
# scope with MemoryMax RP_MEM GiB (default 160) and the snapshot's cert_q/scope_q.sh environment (sched_c105.py's: BLAS
# threads 1, OPENBLAS_CORETYPE=REDACTED_BLAS_KERNEL, S3P_MARG=ndr16, S3P_NO_MWPM=1); RP_PAR at a time (default: every job at once).
# s1replay.py rebuilds the draw from the chunk's seed and compares every field but t_pw and maxrss_mb (frame_c0sha and,
# per target, flag, long, nres, reach, c0sha, rmax_w); it exits 0 iff every replayed draw matches.
# Writes only under RUN (must be empty or new): SNAPSHOT.txt, jobs_replay.tsv, NAME.out (s1replay's stdout), NAME.err,
# rc_jobs_replay.tsv. Exit 0 iff every job exits 0. Run by ops/replay_session_c105.sh start under qrun and the box guard.
# TEST overrides (host00 runs only): GATE_NOSCOPE=1 (no scopes), RP_PY (the python).
# usage: box_rp105.sh replay RUN
set -u
ROLE=${1:?role}; RUN=${2:?run dir}
[ "$ROLE" = replay ] || { echo "unknown role $ROLE"; exit 2; }
G=$(cd "$(dirname "$0")" && pwd -P); KIT=$(cd "$G/.." && pwd -P)
(cd "$KIT" && sha256sum -c --quiet SHA256SUMS) && echo "$(date -u +%FT%TZ) KIT_OK $(sha256sum < "$KIT/SHA256SUMS" | cut -c1-16)" || { echo "KIT MISMATCH"; exit 5; }
TREE=$KIT/snap
(cd "$TREE" && sha256sum -c --quiet SHA256SUMS) || { echo "$TREE does not match its SHA256SUMS"; exit 5; }
P=${RP_PY:-}
[ -n "$P" ] || for p in REDACTED_PATH/venv-box/bin/python REDACTED_PATH/venv/bin/python; do
  [ -x "$p" ] && { P=$p; break; }; done
[ -n "$P" ] && [ -x "$P" ] || { echo "no python"; exit 2; }
LST=$KIT/REPLAY_LIST.txt
mkdir -p "$RUN" || exit 3
RUN=$(cd "$RUN" && pwd -P)
[ -z "$(ls -A "$RUN")" ] || { echo "$RUN is not empty: refusing"; exit 5; }
J=$RUN/jobs_replay.tsv
awk -v kit="$KIT" -v tree="$TREE" -v py="$P" 'NF {
    if (NF != 6 || $1 !~ /^rp_(bulk|L|R)_c[0-9]+_s[0-9]+$/ || $2 !~ /^c105_(bulk|L|R)_c[0-9]+\.jsonl$/ || $3 !~ /^[0-9]+$/ ||
        $4 !~ /^(bulk|L|R)$/ || $6 !~ /^[0-9a-f]+$/ || length($6) != 64 || ($1 in seen)) {bad = NR; exit}
    seen[$1] = 1
    printf "%s\t%s.out\t%s\t%s -I -B s1drv/s1replay.py . 3 %s/in/%s %s code_r2\n", $1, $1, tree, py, kit, $2, $3 }
  END {if (bad) exit 1}' "$LST" > "$J" || { echo "REPLAY_LIST.txt refused: a line malformed or repeated"; exit 5; }
n=$(wc -l < "$J")
[ "$n" -ge 1 ] || { echo "no replay jobs"; exit 5; }
while read -r nm ck s k why sh; do
  [ -n "$nm" ] || continue
  [ -f "$KIT/in/$ck" ] && [ "$(sha256sum < "$KIT/in/$ck" | cut -d' ' -f1)" = "$sh" ] || { echo "chunk file $ck missing or not $sh"; exit 5; }
done < "$LST"
{ echo "snapshot sha256=$(sha256sum < "$TREE/SHA256SUMS" | cut -d' ' -f1)"
  echo "s1replay sha256=$(sha256sum < "$TREE/s1drv/s1replay.py" | cut -d' ' -f1) s1drv sha256=$(sha256sum < "$TREE/s1drv/s1drv.py" | cut -d' ' -f1)"
  echo "python $P $("$P" -c 'import sys; print(sys.version.split()[0])')"
  echo "host $(hostname) list sha256=$(sha256sum < "$LST" | cut -d' ' -f1) jobs $n"; } > "$RUN/SNAPSHOT.txt"
echo "$(date -u +%FT%TZ) box_rp105 role replay: $n jobs, run $RUN, host $(hostname)"
bash "$G/runjobs_gs105.sh" "$J" "$RUN" "$TREE" "${RP_PAR:-$n}" "${RP_MEM:-160}"
rc=$?; echo "$(date -u +%FT%TZ) box_rp105 role replay rc=$rc"; exit $rc
