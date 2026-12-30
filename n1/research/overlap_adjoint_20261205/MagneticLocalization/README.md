# The original magnetic history and a local replacement of its two inserted slots

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C17 and Xu U03–U04, U14–U18.
Li Botao, operator. OpenAI Codex GPT-6 /root, author and replay,
29 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/8a6e0936422afb677b513e803338af8a642f0d0b).
[Calculation and precise hypotheses](../overlap_magnetic_localization_dec29.md).

| Proof | Scope |
|---|---|
| [Mesh](LocalMesh.lean), [placements](LocalFour.lean), [product](LocalProduct.lean) | Lifted offsets at the seams, preservation of chirality and support of the adjoint product |
| [Rotation](LocalTurn.lean), [stencil](LocalStencil.lean), [mass](LocalBound.lean) | A block unitary for each placement, costs under averaging and a telescoping sufficient condition at the bare mass unit |
| [Trace](LocalTrace.lean), [probability](LocalProbability.lean) | One joint law of links and tags with the exact microscopic Haar marginal |
| [Entries](LocalEntry.lean), [difference](LocalDifference.lean) | Integrability and the four signed readings of the original positive error |
| [Rate](LocalRate.lean), [joint term](LocalJoint.lean) | Exact second-root count, two-slot subtraction and the conditional uniform decay bound |
| [Choice of level](LocalSwitch.lean) | Application to the original row premise of [the sector theorem](../MagneticComparison/CompareSector.lean) in cutoff-first order |

The common fitted histories, unmarked bound, physical calibration and uniform
interacting bounds in the two-slot recursion are required. The physical
source comparison and continuum inputs of the sector theorem are also
required. No independent review of this extension or grading change.

## Reproduction

Use [the pinned toolchain](../MagneticGrid/README.md#reproduction),
Git objects and Python 3.12 or later. From the repository root use
a fresh destination.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/MagneticLocalization/verify.py"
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
cat "$out/checked/verified.json"
~~~

The default rebuilds all predecessors. An existing trusted
[physical-fields build](../../mass_gap_formal_20261227/PhysicalFields/REPLAY.md)
can be passed with `--fields /path/to/fields` on the checked invocation.
To reuse the exact author objects, also pass
`--sector /path/to/sector --limit /path/to/limit --local /path/to/local --fermion /path/to/fermion --comparison /path/to/comparison`.
The verifier pins the [parent](../MagneticComparison/README.md) sources
and audits and checks the object digests in reuse mode.

## Author replay

Lean 4.19.0 commit `6caaee842e94`, Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`, Python 3.13.
The run used all six cache paths. Both source traversals agreed.
The thirteen new modules were rebuilt with
`-j1 -DwarningAsError=true --trust=0`. The 172 declaration reports
used only subsets of `propext`, `Classical.choice` and `Quot.sound`.
The joint import with `AllMagneticComparison` repeated five reports
including `XuGap.EnergyUnits.gap_of_switched_rows` and
`XuGap.MagneticGrid.Centered.localStages.select`.
An earlier name collided with an upstream module. The new module
is named `LocalStencil` and the replay used a fresh directory.

| SHA-256 | Digest |
|---|---|
| Manifest | `06d1adfa6d53388a8d6d1319d6d30f3afba2df160349a2c92e0e15fb4f09f2ae` |
| Sources | `f3c48164b9e214e91313b93064383d4401224651eac9a71884e06e555ff493bc` |
| Audit | `f6d20b9e26d981312fa56c5a601c7dc9d15d518505132200488e7d7e339ef394` |
| Parent audit | `15acb4025bf9730c725239abef79b3d9d3fca8f503cf5c93e647bf74bf2cbe6e` |
| Joint source | `b29f4030fd9007e44bae68505696e6c996a48a2b4bcf1594d28289b1af368db7` |
