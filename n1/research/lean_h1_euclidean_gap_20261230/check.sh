#!/usr/bin/env bash
# Run under the pinned mass_gap_formal_20261227 Lake environment.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean --version | grep -F 'version 4.19.0'
(cd "$here" && sha256sum -c SHA256SUMS)
export LEAN_PATH="$tmp:$LEAN_PATH"
compile() {
  local root=$1 module=$2
  lean -j1 --trust=0 -R "$root" -o "$tmp/$module.olean" "$root/$module.lean" \
    >"$tmp/$module.report" 2>&1 || { cat "$tmp/$module.report" >&2; return 1; }
  cat "$tmp/$module.report"
  if grep -E 'warning:|error:|sorryAx|Lean.ofReduceBool|Lean.trustCompiler' "$tmp/$module.report"; then
    return 1
  fi
}
compile "$here" BufferGap
compile "$here" SectorDecay
compile "$here" BandRead
compile "$here" DenseDecay
compile "$here" WordGap
compile "$here" ExactRate
compile "$here" ExactStep
compile "$here" EdgeSymbol
compile "$here" Endpoint
compile "$here" EdgeReading
compile "$here" WordEdge
compile "$here" BoostFibres
compile "$here" OrbitTriple
compile "$here" NoEnergyAtom
compile "$here" ClosedThreshold
compile "$here" OptimalMass
compile "$here" NullRapidity
compile "$here" NullFubini
compile "$here" OrbitNull
compile "$here" EnergyDensity
compile "$here" PhaseDecay
compile "$here" TimeMarginal
compile "$here" TimePolarization
compile "$here" TimeClustering
compile "$here" StrongBoundary
compile "$here" LineAxis
compile "$here" ShiftNull
compile "$here" LineFrequency
compile "$here" NullEvent
compile "$here" LineDensity
compile "$here" LineMarginal
compile "$here" LineClustering
compile "$here" UniformParameter
compile "$here" BoostChain
compile "$here" UniformOrbit
compile "$here" BoostEntries
compile "$here" Drift
compile "$here" BoostShift
compile "$here" Fading
compile "$here" Trajectory
compile "$here" Directions
compile "$here" Spacetime
compile "$here" GenericProbe
compile "$here" LogConvex
compile "$here" IterRatio
compile "$here" SingleBound
compile "$here" ReadRatio
compile "$here" ProbeLimit
compile "$here" EffectiveMass
compile "$here" StrictFinite
compile "$here" ProbeRate
compile "$here" ProbeOutput
compile "$here" ContinuumProbe
compile "$here" Inspect
test "$(grep -c '^THEOREM' "$tmp/Inspect.report")" -eq 130
test "$(grep -c '^DEFINITION' "$tmp/Inspect.report")" -eq 17
test "$(grep -c '^TELESCOPE[[:space:]]identical[[:space:]]20[[:space:]]' "$tmp/Inspect.report")" -eq 3
