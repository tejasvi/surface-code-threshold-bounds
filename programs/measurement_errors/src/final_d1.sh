#!/bin/bash
# developer 2 D1: final analysis, run ONLY after all 12 shards are done (node00, one job at a time, each step <= 590 s).
# usage: bash src/final_d1.sh check     markers + sha256 of every shard, frozen snapshot intact, check_records (structural),
#                                       then the FROZEN an_cert.py with the frozen prereg.json (the registered rule)
#        bash src/final_d1.sh prepare   build analysis_d1/src = frozen src (verified against the frozen SHA256SUMS)
#                                       + src/replay_par.py, for the replay on a machine other than the producer
# Outputs: analysis_d1/*.out (one per step). Every step's exit code is checked explicitly.
set -u
P=work/measurement_errors
F=$P/frozen/cert_d1_20261026T015018Z
A=$P/analysis_d1
PY=work/venv/bin/python
cd "$P" || exit 2
mkdir -p "$A" || exit 2
have=$(sha256sum "$F/prereg.json" | cut -c1-64)
{ [ "${have:0:8}" = "167bae3c" ] && cmp -s "$F/prereg.json" "$P/ots/prereg_d1_167bae3c.json" \
  && cmp -s "$F/SHA256SUMS" "$P/ots/SHA256SUMS_cert_d1_5a421bce.txt"; } \
  || { echo "frozen prereg.json / SHA256SUMS differ from the OTS-stamped copies"; exit 3; }
nbad=0; nok=0
while read -r h rel; do
  g=$(sha256sum "$F/${rel#./}" | cut -c1-64)
  if [ "$g" = "$h" ]; then nok=$((nok + 1)); else echo "mismatch: $rel"; nbad=$((nbad + 1)); fi
done < "$F/SHA256SUMS"
{ [ "$nbad" -eq 0 ] && [ "$nok" -gt 0 ]; } || { echo "FROZEN SNAPSHOT CHECK FAILED ($nbad mismatches, $nok ok)"; exit 3; }
echo "frozen snapshot: $nok files match SHA256SUMS (absolute paths, no cd)"
case "${1:-}" in
  check)
    files=()
    for B in $(seq 0 11); do
      d=cert_runs/shard$B/done_shard$B.txt; o=cert_runs/shard$B/out_shard$B.jsonl
      { [ -f "$d" ] && [ -f "$o" ]; } || { echo "shard $B not complete"; exit 4; }
      want=$(awk '{for (i = 1; i < NF; i++) if ($i == "out_sha256") print $(i + 1)}' "$d")
      got=$(sha256sum "$o" | cut -c1-64)
      [ -n "$want" ] && [ "$want" = "$got" ] || { echo "shard $B: marker sha '$want' != file sha '$got'"; exit 4; }
      command grep -q "^DONE shard $B/12 chunks 15625 " "$d" || { echo "shard $B: marker text"; exit 4; }
      files+=("$o")
    done
    echo "markers OK: 12 shards, every out_sha256 matches" | tee "$A/markers.out"
    sha256sum "${files[@]}" > "$A/out_files.sha256" || exit 5
    bash run1.sh fin_chk 0.05 "$PY" -I -B src/check_records.py "$F/prereg.json" 12 "${files[@]}" > "$A/check_records.out"
    rc=$?; cat "$A/check_records.out"; [ $rc -eq 0 ] || { echo "check_records rc=$rc: STOP"; exit 6; }
    bash run1.sh fin_an 0.05 "$PY" -I -B "$F/src/an_cert.py" "$F/prereg.json" "${files[@]}" > "$A/an_cert.out"
    rc=$?; cat "$A/an_cert.out"; echo "an_cert rc=$rc" ;;
  prepare)
    [ -e "$A/src" ] && { echo "$A/src exists; not overwriting"; exit 7; }
    mkdir "$A/src" && cp -L "$F"/src/*.py "$A/src/" && cp -L src/replay_par.py "$A/src/" || exit 7
    [ "$(find "$A/src" -type l | wc -l)" -eq 0 ] || { echo "symlink in $A/src"; exit 7; }
    for f in "$F"/src/*.py; do
      b=$(basename "$f")
      w=$(awk -v n="./src/$b" '$2 == n {print $1}' "$F/SHA256SUMS")
      g=$(sha256sum "$A/src/$b" | cut -c1-64)
      [ -n "$w" ] && [ "$w" = "$g" ] || { echo "copy of $b does not match the frozen SHA256SUMS"; exit 7; }
    done
    echo "analysis_d1/src ready: frozen src verified + replay_par.py $(sha256sum src/replay_par.py | cut -c1-16)" ;;
  *) echo "usage: bash src/final_d1.sh check|prepare"; exit 1 ;;
esac
