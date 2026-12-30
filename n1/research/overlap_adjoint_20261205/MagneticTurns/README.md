# The integrated loss from the preceding magnetic noise

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C17 and Xu U03–U04, U14–U18.
Li Botao, operator. OpenAI Codex GPT-6 /root, author and replay,
30 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/35f2eb7f3fb264aafb2dac161aec0d4f4ce51ab1).
[Calculation and hypotheses](../overlap_magnetic_turns_dec30.md).

| Proof | Scope |
|---|---|
| [Site](TurnSite.lean), [color](TurnColor.lean), [squares](TurnSquare.lean) | Two opposite rotations, seam, Haar invariance, three color axes, weighted positive quadratic inequality |
| [Rows](TurnRows.lean), [tile](TurnTile.lean), [draw](TurnDraw.lean) | Exact diagonal and change of a residual tile, unitary changes outside the first mask |
| [Law](TurnLaw.lean), [sums](TurnSum.lean), [projection](TurnProjection.lean) | Integrate the preceding draw at fixed tag and finer input, average placements, apply the strict estimate twice |
| [Raw arguments](TurnRaw.lean), [history](TurnHistory.lean) | Integrate the current draw, restrict output slots and iterate with the correct first and last rates |
| [Price](TurnPrice.lean), [return](TurnReturn.lean) | Two-sided harmonic comparison, signed scalar and wave sum, final held field |
| [Limit](TurnLimit.lean), [sector](TurnSector.lean) | Conditional physical lower bound and implication for the sector gap |

The rotation estimate uses raw fine arguments for the fermion rows.
The interacting unmarked estimate, uniform signed sum, physical
identification and continuum field hypotheses remain inputs.
No independent review or score change is claimed.

## Reproduction

Use [the pinned toolchain](../MagneticGrid/README.md#reproduction),
Git objects and Python 3.12 or later. From the repository root use
a fresh destination.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/MagneticTurns/verify.py"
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
`--sector /path/to/sector --limit /path/to/limit --local /path/to/local --fermion /path/to/fermion --comparison /path/to/comparison --localization /path/to/localization --separated /path/to/separated --loss /path/to/loss`.
The verifier pins the [parent](../MagneticLoss/README.md) sources
and audits and checks the object digests in reuse mode.

## Author replay

Lean 4.19.0 commit `6caaee842e94`, Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`, Python 3.13.
The run used the nine cache paths. Both source traversals agreed.
All fifteen new modules were rebuilt with
`-j1 -DwarningAsError=true --trust=0`. The 120 declaration reports
used only subsets of `propext`, `Classical.choice` and `Quot.sound`.
The joint import with `AllMagneticLoss` repeated eight reports
including `XuGap.EnergyUnits.gap_of_native_noise` and
`XuGap.MagneticGrid.Centered.Schedule.harmonic_sum`.

| SHA-256 | Digest |
|---|---|
| Manifest | `1f5e9f56a459429ab038d83ee584d377a37fde01241a5e53bfb03b16b7c0d9bc` |
| Sources | `d1c9596dfa3b35290bc8e50b048b768f416e260251bf59cba15ff2dacebe6fd7` |
| Audit | `88201899b9f1bba532f38c5a236ae4d235f9daddbccec39a04e4ca82026bfd26` |
| Parent audit | `a79dd0e9541d2e692ec4b5b85aed5996603fe5ff8012f6d81a5f954e682ab541` |
| Joint source | `189436a31664ec3bf058b421ee94362477279f4601721a97d0dee04e4d2a4912` |
