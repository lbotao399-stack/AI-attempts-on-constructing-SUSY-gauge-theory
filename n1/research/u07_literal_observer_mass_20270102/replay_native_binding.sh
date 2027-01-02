#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_BIN:?set exact Lean 4.32.0 executable}"
: "${MATHLIB_PROJECT:?set pinned fully built Mathlib project}"
LEAN_BIN=$(realpath "$LEAN_BIN")
MATHLIB_PROJECT=$(realpath "$MATHLIB_PROJECT")
D=n1/research/u07_literal_observer_mass_20270102
U=n1/research/u04_original_full_incident_native432_20261230/XuGap
R=${REPLAY_ROOT:-$(mktemp -d)}
mkdir -p "$R/XuGap" "$R/$D"
R=$(realpath "$R")
"$LEAN_BIN" --version | grep -F 8c9756b28d64dab099da31a4c09229a9e6a2ef35
test "$(git -C "$MATHLIB_PROJECT/.lake/packages/mathlib" rev-parse HEAD)" =   81a5d257c8e410db227a6665ed08f64fea08e997
test "$(sha256sum "$MATHLIB_PROJECT/lake-manifest.json" | cut -d' ' -f1)" =   357c14078b3355546494d9a1b9a48fc3759fd2ccc15d0adb9ca59a1ac7a83826
for n in ActualSU2HaarU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01; do
  cp "$U/$n.lean" "$R/XuGap/"
done
for n in PathMass ChargedPair NativeTransport NativeBinding; do
  cp "$D/$n.lean" "$R/$D/"
done
grep '\.lean$' "$D/NATIVE-DONOR-OBJECTS.sha256" > "$R/donor-sources.sha256"
cp "$D/SOURCES.sha256" "$R/local-sources.sha256"
(cd "$R"; sha256sum -c donor-sources.sha256)
grep -E '(PathMass|ChargedPair|NativeTransport|NativeBinding)\.lean$'   "$R/local-sources.sha256" > "$R/local-lean.sha256"
(cd "$R"; sha256sum -c local-lean.sha256)
export LEAN_PATH="$R:$(printf '%s:' "$MATHLIB_PROJECT"/.lake/packages/*/.lake/build/lib/lean)"
cd "$R"
for n in ActualSU2HaarU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01; do
  "$LEAN_BIN" --root="$R" --trust=0 -j1 -DwarningAsError=true     -o "XuGap/$n.olean" "XuGap/$n.lean" > "$n.log" 2>&1
  echo "PASS $n"
done
for n in PathMass ChargedPair NativeTransport NativeBinding; do
  "$LEAN_BIN" --root="$R" --trust=0 -j1 -DwarningAsError=true     -o "$D/$n.olean" "$D/$n.lean" > "$n.log" 2>&1
  echo "PASS $n"
done
python - <<'PY'
import pathlib,re
allow={'propext','Classical.choice','Quot.sound'}
expected={'ActualSU2HaarU01':9,'ActualFiniteSU2OverlapU01':9,
          'ActualU1GaugeAdmissionU01':17,'ActualU1AdjointAlgebraU01':17,
          'NativeBinding':14}
for name,n in expected.items():
    hits=re.findall(r"depends on axioms:\s*\[([^]]*)\]",pathlib.Path(name+".log").read_text(),re.S)
    assert len(hits)==n,(name,len(hits),n)
    assert all({x.strip() for x in h.split(",")} <= allow for h in hits),name
    print(name,len(hits),"standard-axiom reports")
PY
printf 'Replay outputs: %s\n' "$R"
