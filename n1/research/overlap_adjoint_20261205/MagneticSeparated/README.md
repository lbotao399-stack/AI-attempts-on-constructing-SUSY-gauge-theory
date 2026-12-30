# Four separated insertions on the same magnetic history

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C17 and Xu U03–U04, U14–U18.
Li Botao, operator. OpenAI Codex GPT-6 /root, author and replay,
29 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/94d69593422238b784a8203087e6c1f363996e33).
[Calculation and hypotheses](../overlap_magnetic_separated_dec29.md).

| Proof | Scope |
|---|---|
| [Polarization](ApartPrice.lean), [minors](ApartFactor.lean), [price](ApartWords.lean) | Complex four-column reading, domination by the positive original pair, rank at most six, stability under the unmarked error |
| [Exclusions](ApartSeven.lean), [patch](ApartChart.lean) | Seven large pairs, a nonzero off-diagonal on four distant sites, both geometric conditions on the terminal scale |
| [Pullback](ApartPull.lean), [held measure](ApartKernel.lean), [entries](ApartDensity.lean), [recovery](ApartHeld.lean) | Exact complex integral at one terminal field for the actual unmarked substitution |
| [Comparison](ApartBound.lean), [support](ApartReach.lean), [length](ApartLength.lean), [change](ApartCut.lean) | Return to the original source via one extra length moment and a common evaluation at fixed intermediate scale |
| [Limits](ApartLimit.lean), [sector](ApartSector.lean) | Cutoff-first selection and conditional spectral threshold on the same physical sector |

The unmarked and calibrated interacting estimates, the common
physical source tests and the continuum field and expansion
hypotheses are required. No new independent review or grade change.

## Reproduction

Use [the pinned toolchain](../MagneticGrid/README.md#reproduction),
Git objects and Python 3.12 or later. From the repository root use
a fresh destination.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/MagneticSeparated/verify.py"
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
`--sector /path/to/sector --limit /path/to/limit --local /path/to/local --fermion /path/to/fermion --comparison /path/to/comparison --localization /path/to/localization`.
The verifier pins the [parent](../MagneticLocalization/README.md) sources
and audits and checks the object digests in reuse mode.

## Author replay

Lean 4.19.0 commit `6caaee842e94`, Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`, Python 3.13.
The run used the seven cache paths. Both source traversals agreed.
All fifteen new modules were rebuilt with
`-j1 -DwarningAsError=true --trust=0`. The 101 declaration reports
used only subsets of `propext`, `Classical.choice` and `Quot.sound`.
The joint import with `AllMagneticLocalization` repeated five reports
including `XuGap.EnergyUnits.gap_of_separated_rows` and
`XuGap.MagneticGrid.Centered.separatedStages.original`.
Direct composition of the column measurability result exceeded
the elaboration limit. The checked proof fixes the terminal field
and composes the matrix entries on that slice.

| SHA-256 | Digest |
|---|---|
| Manifest | `d5c921c8761d1be590d6d1591abcb0842b1f2bb64f7365c6680d0e43e65ad0f1` |
| Sources | `f919c80a2f958318081bde156b44acb4dcfe4abc73a242fc68d67f0bf4d626a1` |
| Audit | `5fbf7a588678755fc71f9c346631d13b32154a35dba73b2a654b7f96c4253eaa` |
| Parent audit | `f6d20b9e26d981312fa56c5a601c7dc9d15d518505132200488e7d7e339ef394` |
| Joint source | `2f3c6920a78e751c27798a1b8f7aebfe656f64f18be3761a37aa5e9d50f9b576` |
