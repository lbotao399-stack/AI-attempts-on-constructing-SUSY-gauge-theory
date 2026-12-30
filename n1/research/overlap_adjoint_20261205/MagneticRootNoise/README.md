# Root gauge variations and a finite Poisson correction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C17 and Xu U03–U04, U14–U18.
Li Botao, operator. OpenAI Codex GPT-6 /root, author and replay,
30 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2d385d748e198a5185106a8f8ba2905b2cb6c203).
[Calculation and hypotheses](../overlap_magnetic_root_noise_dec30.md).

| Proof | Scope |
|---|---|
| [Site](RootSite.lean), [Green](RootGreen.lean) | Actual four-dimensional periodic sites and bonds, existence and uniqueness of the centered Poisson solution, trial lower bound |
| [Variance](RootVariance.lean), [response](RootResponse.lean) | Color trace, matrix decomposition, gradient copies on literal paths, averaged variance in the auxiliary limit |
| [Ceiling](RootCeiling.lean) | Conditional divergence of the signed cost in integration order with the preceding noise |
| [Modes](RootModes.lean), [finite filter](RootFilter.lean) | Exact Fourier error and a path from each endpoint of every retained bond |
| [Shell](RootShell.lean), [local estimate](RootLocal.lean) | Two frequency ranges and the excess variance at arbitrary period |
| [Calendar](RootCalendar.lean) | A single radius choice with total excess bounded by $1440/A$ at all depths |

The obstruction requires the response and matching hypotheses in
`Schedule.rootFit`. The local bound concerns the excess over the
Poisson optimum in the longitudinal problem. The transverse estimate,
full interacting history and sector inputs remain open.
No independent review or grade change is claimed.

## Reproduction

Use [the pinned toolchain](../MagneticGrid/README.md#reproduction),
Git objects and Python 3.12 or later. From the repository root use
a fresh destination.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/MagneticRootNoise/verify.py"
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
`--sector /path/to/sector --limit /path/to/limit --local /path/to/local --fermion /path/to/fermion --comparison /path/to/comparison --localization /path/to/localization --separated /path/to/separated --loss /path/to/loss --turns /path/to/turns`.
The verifier pins the [parent](../MagneticTurns/README.md) sources
and audits and checks the object digests in reuse mode.

## Author replay

Lean 4.19.0 commit `6caaee842e94`, Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`, Python 3.13.
The run used the ten cache paths. Both source traversals agreed.
All ten new modules were rebuilt with
`-j1 -DwarningAsError=true --trust=0`. The 115 declaration reports
used only subsets of `propext`, `Classical.choice` and `Quot.sound`.
The joint import with `AllMagneticTurns` repeated ten reports
including `XuGap.MagneticGrid.Centered.rootFit.cutoff` and
`XuGap.MagneticGrid.Centered.rootLimit.calendar`.

| SHA-256 | Digest |
|---|---|
| Manifest | `55e666208e6b207396b887ef74627133df06d127ffe27e2dc5171cb0a1498571` |
| Sources | `786f83bad8954df49efc09abd3672d99e32856a88b7f26738a5a5af3ae0be22a` |
| Audit | `28d8a7e8d43542533c322137acfa87ee73427c30e272fc25796eb5c863cd034c` |
| Parent audit | `88201899b9f1bba532f38c5a236ae4d235f9daddbccec39a04e4ca82026bfd26` |
| Joint source | `18bd0369f8fbe96b8448976ab9502771d6166111abf6339540b78c4e43feca68` |
