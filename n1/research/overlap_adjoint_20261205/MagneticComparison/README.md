# One-row estimates for the original magnetic pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, C16–C17, Xu U03–U04 and U14–U18.
Li Botao, operator. OpenAI Codex GPT-6 /root, author and replay,
29 December 2026 UTC. [Calculation](../overlap_magnetic_comparison_dec29.md).
[Input e1fb8118](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e1fb8118ffb04275ae5ba4164b797757c8d67a3d).
No independent review of this extension or grade change.

| Source | Checked statement |
|---|---|
| [Paired columns](ComparePair.lean) | Positivity, null directions and spanning when the reading is positive |
| [Exchange](CompareExchange.lean) | Two replacements with only single-row errors, both original insertion factors |
| [Pullback](ComparePull.lean) | Spin signs, exact row pullback and one-step integration |
| [Return](CompareReturn.lean) | Arbitrary depth, held margin, noise factor and both physical cell integrals |
| [Unprojected slots](CompareRaw.lean) | Exact leading minor and a word bound for the four raw insertions |
| [Signal](CompareSignal.lean) | One interior pair detected on the unmarked ket |
| [Averaging](CompareAverage.lean) | Selection on the magnetic patch and lower bound in the cutoff-first filter |
| [Full paths](CompareSwitch.lean) | Original Haar marginal, one-row sufficient condition, fixed accuracy before the limits |
| [Sector](CompareSector.lean) | Conditional application with the same scalar, charges and translation generators |

The unmarked interacting estimate, localized comparisons with vanishing
integrated error, physical A/P tests and continuum hypotheses are explicit
inputs. The [official U1 gate](../../mass_gap_formal_20261227/COMPLETION.md)
remains open. [Tight (2)](../overlap_window_tight_dec29.md) on the
increasing antiperiodic schedule does not supply a fixed-ratio periodic
magnetic estimate without further proof.

## Reproduction

Use [the pinned toolchain](../MagneticGrid/README.md#reproduction),
Git objects and Python 3.12 or later. From the repository root use
a fresh destination.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/MagneticComparison/verify.py"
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
`--sector /path/to/sector --limit /path/to/limit --local /path/to/local --fermion /path/to/fermion`.
The verifier pins the [parent](../MagneticFermion/README.md) sources
and audits and checks the object digests in reuse mode.

## Author replay

Lean 4.19.0 commit `6caaee842e94`, Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`, Python 3.13.
The run used all five cache paths and
`-j1 -DwarningAsError=true --trust=0`. Both source traversals agreed.
All 123 theorem reports used only subsets of `propext`,
`Classical.choice` and `Quot.sound`. The joint import with
`AllMagneticFermion` rechecked `XuGap.EnergyUnits.gap_of_switched_rows`,
giving 124 reports across ten compilations.

| SHA-256 | Digest |
|---|---|
| Manifest | `cd90d3b8841ecc4289fb633375af81d94e291095d4cd6bbc4c59c9efd734b2c8` |
| Sources | `a4ca28999ca36f5151a8cec986a9d501935e80c9d590d8c4b8de6172f1499906` |
| Audit | `15acb4025bf9730c725239abef79b3d9d3fca8f503cf5c93e647bf74bf2cbe6e` |
| Parent audit | `c19c460509f9088f0fc229d5a85d2cd7f80f759d74d6995fd2e8ee85d2aa62e7` |
