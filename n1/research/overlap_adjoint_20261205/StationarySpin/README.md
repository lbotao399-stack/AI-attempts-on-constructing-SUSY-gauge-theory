# Spin change along a stationary occupied history

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Li Botao, operator. OpenAI Codex GPT-6 /root, 30 December 2026 UTC.
Adjoint overlap C16–C17, Xu U03–U04 and U16.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/62496c52042af2db01df9e668d476e93558a40d8).
[Derivation and constants](../overlap_stationary_spin_dec30.md).

| Lean source | Statement |
|---|---|
| [Curvature](StationarySpinCurvature.lean) | Adjoint control of based loop coordinates and winding terms |
| [Endpoints](StationarySpinEndpoints.lean) | Lifted spin phases on the original periodic ordered rows |
| [Average](StationarySpinAverage.lean) | Quaternionic reality and invariance of both bounds under averaging |
| [Rows](StationarySpinRows.lean) | Joint directed costs of the two degrees and the initial graph |
| [Projection](StationarySpinProjection.lean) | Ordinary graph and rooted difference after both projections |
| [Step](StationarySpinStep.lean) | One smallness threshold and the positive Gram root comparison |
| [Continuity](StationarySpinContinuity.lean) | Continuous dependence on links through all ordered series |
| [Integration](StationarySpinIntegration.lean) | Summed error and normalized occupied densities |
| [Order](StationarySpinOrder.lean) | Matching incoming rows, fine periods and odd widths at each transfer |
| [History](StationarySpinHistory.lean) | One primary recursion and the original finest Wilson and collar factor |

In `XuGap.MagneticGrid.SignedCell`, see `adjoint_based_square`,
`inputGraph_projection`, `stationary_step_bound`, `physicalHalf_widths`,
`primary_history`, `primary_Haar_history` and `primary_bare_history`.
The last three statements assume the primitive estimates along
the recursion. They concern occupied moduli on regular fields.
They supply no identification of the full interacting evolution,
rough histories, source insertions or physical gap. No new
independent review or grade change is claimed.

## Reproduction

Use [the pinned toolchain](../MagneticGrid/README.md#reproduction),
Git objects and Python 3.12 or later. From the repository root use
a fresh destination.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/StationarySpin/verify.py"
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
' "$driver" "$out/checked"
)
cmp "$out/sources/sources.json" "$out/checked/sources.json"
cmp "$out/sources/donors.json" "$out/checked/donors.json"
cat "$out/checked/verified.json"
~~~

The default rebuilds the transitive closure of 1,784 donor modules
before the new modules. The optional argument
`--donors /path/to/objects` on the second invocation accepts only
the complete set of donor objects with the pinned aggregate digest.
The tree under that path must match the module names. The driver
resolves donor sources from the pinned Git tree in both modes.
Use the default when those exact objects are unavailable.

The import surface of `XuGap` uses the same first 19 lines as
the PhysicalFields driver. Four inherited stationary modules add
the dependency reports specified by [MagneticHistory](../MagneticHistory/PINNED_AUDIT.json).
In `LocalBounds.Small` Lean checks 72 further reports inside
the original `#guard_msgs` commands.

## Author replay

Lean 4.19.0 commit `6caaee842e94`, Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`, Python 3.13.
The author used `--donors` with 1,784 digest-checked objects.
Both source traversals agreed. The ten new modules and their joint
import were rebuilt with `-j1 --trust=0 -DwarningAsError=true`.
All 121 individual reports and 56 joint queries passed. A second
parse verified the exact names, axiom sets, reports and source bytes.
Only `propext`, `Classical.choice` and `Quot.sound` were permitted.
The inherited report parser also passed on 10,541 reports from
saved donor logs. This last check reused earlier builds.

| SHA-256 | Digest |
|---|---|
| Manifest | `f0807deaf5d0423130a13f48909b261a80d04e9ba9228a9ead8c61b9c88d315a` |
| Sources | `b42f8fd09c50df07f424b5cc5296414acba461c79f09f6d05e0d2b0dba34be41` |
| Author audit | `ef867b28e1b20d6f70b623593bb8f9b7f0ed12c04c33ba891b07948a6d8701de` |
| Donor sources | `6beb3f41d755104546974ebc4cb4bf2fa5ee372507137817c6b1af0be020ea2b` |
| Donor objects | `7086e5ecba0806dd689301ddff6b82e98b49c89bd592b513b94525b87e00d599` |
