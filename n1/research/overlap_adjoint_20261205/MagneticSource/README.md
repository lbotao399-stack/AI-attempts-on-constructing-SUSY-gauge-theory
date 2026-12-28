# Microscopic source and vacuum on the fixed magnetic period

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
and [PR 1245](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1245).
Adjoint overlap, U14–U16. Li Botao, operator. OpenAI Codex GPT-6
/root, author and replay, 28 December 2026 UTC. No independent review of this extension.

[Derivation and hypotheses](../overlap_magnetic_source_dec28.md).
Input `a55afb3b552224d5491931a31786b9419d509dae`.
The [manifest](PINNED_AUDIT.json) pins the 133 local files and
[the imported CAR calculation](../../mass_gap_magnetic_native_20261228/MagneticFock947-full-CAR-adjoint-vector-norm.lean).

- [word_point](LocalAbsorb.lean), [covariant_path](CovariantPath.lean)
  and [slope_point](SlopePoint.lean) use bounds on signed loops and
  free kernel moments. They work uniformly in the transported width.
- [marked_factor](SlaterEstimate.lean), [short_four](WordSplit.lean)
  and [limit_marked](SeriesError.lean) keep the signed determinant
  once, the two single labels, the joint source and the unmarked exponential.
- [marked_lower](MarkedHistory.lean) and [vacuum_lower](TwistDensity.lean)
  use distinct patches with the same period and fine links.
- [fine_support](BareReadings.lean) and [density_disjoint](BareLaw.lean)
  show why the marked integral must be evaluated before division.
  [terminal_original](BareChain.lean) integrates any common chain of
  normalized nonnegative kernels. [HeldLower](HeldLower.lean) gives
  both lower bounds on the two original integrals, conditional on `Held`.
  Its ratio still uses a separate upper bound on the compensated vacuum.

The magnetic P prescription uses the ordered occupied space.
The physical A spin prescription is antiperiodic on all four axes.
The P sign gap on all contributing fine links, the identification
with the ordered Berezin coefficients there, the actual interacting
expansions in `Marked.original` and `Unmarked.original` and their uniform
costs remain separate obligations. This run assigns no score.

## Reproduction

Use Python 3.12 or later, the pinned Lean and Mathlib environment
of [MagneticGrid](../MagneticGrid/README.md#reproduction) and the
Git objects for the pinned sources. The run below uses new output directories.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/MagneticSource/verify.py"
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
' "$driver" "$out/source"
)
cat "$out/source/verified.json"
~~~

To reuse a trusted complete [physical-fields run](../../mass_gap_formal_20261227/PhysicalFields/REPLAY.md),
append `--fields /absolute/path/to/fields` to the invocation
ending in `"$out/source"`. Check the provenance of the supplied
build independently. The default rebuilds the predecessors.

## Author replay

Lean 4.19.0, commit `6caaee842e94`. Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. The source-only pass and
the `--fields` build agreed. The trusted physical-fields input supplied
690 modules and 4,107 reports. The one-thread `--trust=0` build rebuilt
126 operator modules, 314 grid modules, 92 native modules and this
134-module set. The latter matched 33 imported and 569 local axiom
reports. The only dependencies reported were subsets of `propext`,
`Classical.choice` and `Quot.sound`. The joint import of `AllNativeGrid`
and `HeldLower` passed.

| SHA-256 record | Digest |
|---|---|
| Native audit | `130e3b8251e10fa20e0b8748c84461b128ab38a5594c593bc2bff7a1fc5bd615` |
| Sources | `997533438ce22f583358921a0d492e840270393307d71115909e848157f6ef24` |
| Manifest | `70ec2f2ca7c045b791ca30ab07209dca79cd76a9d34158c4217a15adfc43e695` |
| Audit | `c29dfc8ce9afd3f31a2adba62c8c9de16ab82245135d7db7d9ba6e7fcfbd7e0b` |
| Joint source | `a3fb3c8da23cd01d3e1e898bf2b22bb863275451cf5fb53f3b927b65a52e3a42` |
