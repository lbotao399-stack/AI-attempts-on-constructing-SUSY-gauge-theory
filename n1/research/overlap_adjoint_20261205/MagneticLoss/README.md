# Positive fourth coefficient on the original magnetic history

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C17 and Xu U03–U04, U14–U18.
Li Botao, operator. OpenAI Codex GPT-6 /root, author and replay,
29 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/d7da67de4e5460aeb47d1298a4692f2a9553f5bf).
[Calculation and hypotheses](../overlap_magnetic_loss_dec29.md).

| Proof | Scope |
|---|---|
| [Columns](LossColumn.lean), [completion](LossFrame.lean), [trace](LossTrace.lean), [squares](LossSquare.lean) | Nonnegative paired response on unmodified densities and exact defect at both masks |
| [Mean](LossMean.lean), [placement](LossPlacement.lean) | Exact contribution from shifted tiles and discarded output slots |
| [Draw](LossDraw.lean), [weight](LossWeight.lean), [rate](LossRate.lean) | Integrability and one-step loss on the common tag and link law |
| [Bare pair](LossBare.lean), [flow](LossFlow.lean), [return](LossReturn.lean) | Correct spin factor, signed scalar and wave product, last held field |
| [Limit](LossLimit.lean), [sector](LossSector.lean) | Conditional physical lower bound and implication for the sector gap |

The interacting unmarked estimate, uniform signed sum, physical
identification and continuum field hypotheses remain inputs.
No independent review or score change is claimed.

## Reproduction

Use [the pinned toolchain](../MagneticGrid/README.md#reproduction),
Git objects and Python 3.12 or later. From the repository root use
a fresh destination.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/MagneticLoss/verify.py"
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
`--sector /path/to/sector --limit /path/to/limit --local /path/to/local --fermion /path/to/fermion --comparison /path/to/comparison --localization /path/to/localization --separated /path/to/separated`.
The verifier pins the [parent](../MagneticSeparated/README.md) sources
and audits and checks the object digests in reuse mode.

## Author replay

Lean 4.19.0 commit `6caaee842e94`, Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`, Python 3.13.
The run used the eight cache paths. Both source traversals agreed.
All fourteen new modules were rebuilt with
`-j1 -DwarningAsError=true --trust=0`. The 117 declaration reports
used only subsets of `propext`, `Classical.choice` and `Quot.sound`.
The joint import with `AllMagneticSeparated` repeated six reports
including `XuGap.EnergyUnits.gap_of_measured_loss` and
`XuGap.MagneticGrid.Centered.measuredLoss.return_pair`.

| SHA-256 | Digest |
|---|---|
| Manifest | `7d568aa00cc768dafc24332df940f0407bd6548b155ddf5e45baf8dc8e28c8cf` |
| Sources | `2b5214186f1003f410b8ab09838502a785c7410badac91d4b9422a557475a09c` |
| Audit | `a79dd0e9541d2e692ec4b5b85aed5996603fe5ff8012f6d81a5f954e682ab541` |
| Parent audit | `5fbf7a588678755fc71f9c346631d13b32154a35dba73b2a654b7f96c4253eaa` |
| Joint source | `702db8ba9764f963ef5911c754ad8d1adac75de2822909c180865418ef59ded2` |
