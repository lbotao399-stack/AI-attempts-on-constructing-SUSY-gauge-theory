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
compile "$here/../overlap_e07_physical_scope_20261229" AssignmentTests
compile "$here" SummableTests
compile "$here" AssignmentLimit
compile "$here" DyadicWeights
compile "$here" SharpTests
compile "$here" MultiplierTests
compile "$here" PeriodicModes
compile "$here" TorusPartial
compile "$here" JetDecay
compile "$here" JetModes
compile "$here" WindowSeries
compile "$here" PeriodicAssignment
compile "$here" SmoothWindow
compile "$here" JetProduct
compile "$here" SmoothSupport
compile "$here" SmoothDomain
compile "$here" BoxTests
compile "$here" FiniteGlue
compile "$here" SignedGlue
compile "$here" CutoffEstimates
compile "$here" AtlasTransfer
compile "$here" SupportedAtlas
compile "$here" SupportedLimit
compile "$here" BorelModes
compile "$here" DensityAction
compile "$here" PartitionBound
compile "$here" SimplePartition
compile "$here" VariationNorm
compile "$here" BorelAssignment
compile "$here" BorelReading
compile "$here" MeasuredLift
compile "$here" Representatives
compile "$here" RetainedReading
compile "$here" PointwiseLift
compile "$here" MeasureBound
compile "$here" ScalarNet
compile "$here" VectorLimit
compile "$here" VariationLimits
compile "$here" SimpleAction
compile "$here" SimpleDiff
compile "$here" ProductBudget
compile "$here" SimpleBound
compile "$here" SeriesMeasure
compile "$here" Weight
compile "$here" SimpleLimit
compile "$here" WeightExists
compile "$here" IndicatorWeight
compile "$here" ModeBudget
compile "$here" LeastBudget
compile "$here" VectorBox
compile "$here" WeightedSeries
compile "$here" VectorAssignment
compile "$here" VectorLift
compile "$here" Inspect
test "$(grep -c '^THEOREM' "$tmp/Inspect.report")" -eq 107
test "$(grep -c '^DEFINITION' "$tmp/Inspect.report")" -eq 39
