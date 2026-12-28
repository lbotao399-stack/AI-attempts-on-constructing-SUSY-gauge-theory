# Separated magnetic tests in common physical units

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
and [PR 1245](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1245).
Adjoint overlap, U14–U16. Li Botao, operator. OpenAI Codex GPT-6
/root, author and replay, 28 December 2026 UTC. No independent review of this extension.

[Derivation](../overlap_magnetic_test_dec28.md).
Input `10bd702a131420671b57295006c550d0e4759a9f`.
The [manifest](PINNED_AUDIT.json) pins 52 local files.

- [JetCost](JetCost.lean) and [JetIntegral](JetIntegral.lean)
  keep the two orders of the single insertions and the joint label.
  [JetBounds](JetBounds.lean) uses the same expansion and counterterm
  for both upper bounds. It requires [Held](../MagneticSource/HeldLower.lean)
  on the two lower patches and `JointTags` for the actual terminal densities.
- [SharedLimits](SharedLimits.lean) takes the cutoff limit first at each
  physical period and then the large-period limit. [SharedFamily](SharedFamily.lean)
  preserves both limits on refinement for a countable bounded family.
- [MeshAnchor](MeshAnchor.lean) fixes the common value with the two
  winding profiles. [MeshSigned](MeshSigned.lean) extends the center
  readings to all continuous real periodic tests with separated closed
  supports, assuming [AtCenters](MeshValue.lean) and the local Ward motion.
- [MeshNeutral](MeshNeutral.lean) identifies the scalar under the
  local comparison. [MeshGap](MeshGap.lean) obtains one positive
  invariant-mass threshold under the specified continuum inputs.

The interacting expansions, bounds, common Ward data and construction
of the physical sector remain hypotheses. This replay concerns the
ordered magnetic occupation prescription. It assigns no score.

## Reproduction

Use Python 3.12 or later, the pinned Lean and Mathlib environment
of [MagneticGrid](../MagneticGrid/README.md#reproduction) and the
Git objects for the pinned sources. The run below uses new output directories.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/MagneticTest/verify.py"
out=$(mktemp -d)
python3 -I -B -W error "$driver" "$out/sources" --sources-only
(
  cd n1/research/mass_gap_formal_20261227
  lake env python3 -I -B -c '
import os, sys
from pathlib import Path
here = Path(".lake/build/lib/lean").resolve()
os.environ["LEAN_PATH"] = os.pathsep.join(
    p for p in os.environ["LEAN_PATH"].split(os.pathsep)
    if p and Path(p).resolve() != here)
os.execv(sys.executable, [sys.executable, "-I", "-B", "-W", "error", "-u", *sys.argv[1:]])
' "$driver" "$out/test"
)
cat "$out/test/verified.json"
~~~

To reuse a trusted complete [physical-fields run](../../mass_gap_formal_20261227/PhysicalFields/REPLAY.md),
append `--fields /absolute/path/to/fields` to the invocation
ending in `"$out/test"`. Check the provenance of the supplied
build independently. The default rebuilds the predecessors.

## Author replay

Lean 4.19.0, commit `6caaee842e94`. Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. The source-only pass and
the `--fields` build agreed. The trusted physical-fields input supplied
690 modules and 4,107 reports. The one-thread `--trust=0` build rebuilt
126 operator modules, 314 grid modules, 92 native modules, 134 source
modules and this 52-module set. All 209 local reports matched. The only
dependencies reported were subsets of `propext`, `Classical.choice`
and `Quot.sound`. The joint import of `AllMagneticSource` and `MeshGap` passed.

| SHA-256 record | Digest |
|---|---|
| Source audit | `c29dfc8ce9afd3f31a2adba62c8c9de16ab82245135d7db7d9ba6e7fcfbd7e0b` |
| Sources | `01f7532b6671a23cb37592b8a447278df0f9289673f41e2bc59fdee490ad9aaf` |
| Manifest | `b72e6b2fcabb9a96bc8c6ebdd2a443abd0d2af9fef992aebbec33699112a29a2` |
| Audit | `a9888dceb055db26b7ff96de2ef1a289c9784072b63574e01b8d327dc6fe4ec1` |
| Joint source | `2a6d2d408795f9b00f58ec0f5fb087d691fbe383125d518b08e6c006884471c8` |
