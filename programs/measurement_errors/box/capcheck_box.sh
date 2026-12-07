#!/bin/bash
# developer 2: run ON a box. Exit 0 iff the MemoryMax caps of all active qec-* units plus NEW_GB stay <= 90% of MemTotal.
# usage: bash capcheck_box.sh NEW_GB      (prints: active units, summed caps, new cap, limit, all in GB)
set -u
NEW=$(( $1 * 1024 * 1024 * 1024 ))
TOT=$(awk '/^MemTotal:/ {print $2 * 1024}' /proc/meminfo)
S=0; N=0
for u in $(systemctl list-units 'qec-*' --state=active,activating --no-legend --plain | awk '{print $1}'); do
  m=$(systemctl show -p MemoryMax --value "$u")
  case "$m" in ''|infinity) m=$TOT ;; esac
  S=$(( S + m )); N=$(( N + 1 ))
done
LIM=$(( TOT / 10 * 9 ))
echo "active_units=$N caps_GB=$(( S >> 30 )) new_GB=$(( NEW >> 30 )) limit_GB=$(( LIM >> 30 ))"
[ $(( S + NEW )) -le "$LIM" ]
