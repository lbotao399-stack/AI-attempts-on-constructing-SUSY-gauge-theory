#!/bin/bash
# replay: rerun each production script under guard.sh into replay/, compare with saved outputs modulo timing fields
cd "$(dirname "$0")"; mkdir -p replay
norm() { sed -E 's/\(([0-9.]+)s\)/(T)/g; s/\[time [0-9.]+s\]/[time]/' "$1" | shasum | cut -c1-12; }
while read -r o args; do
  [ -z "$o" ] && continue
  ./guard.sh replay/$o $args
  echo "$o: orig $(norm $o.out) replay $(norm replay/$o.out)  $(awk '/real/{print $1"s"}' replay/$o.err) $(awk '/maximum resident/{print int($1/1e6)"MB"}' replay/$o.err) $(grep 'GUARD: killed' replay/$o.err)"
done <<LIST
${REPLAY_LIST}
LIST
