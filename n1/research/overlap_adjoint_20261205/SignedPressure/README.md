# Occupied Gram logarithms and the rectangular determinant

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Li Botao, operator. OpenAI Codex GPT-6 /root, 30 December 2026 UTC.
Adjoint overlap C16–C17, Xu U03–U04.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42a81928e1875a6eeb373e76d745aff12588e321).
[Proof and constants](../overlap_signed_pressure_dec30.md).

| Lean source | Checked statement |
|---|---|
| [Segment](SignedPressureSegment.lean) | Inverse on the closed interpolation interval and scalar primitive |
| [Kernel](SignedPressureKernel.lean) | Spectral logarithm, trace identity, weighted integral estimate |
| [Lift](SignedPressureLift.lean) | Inverse comparison for every interpolation parameter with the same curvature bound |
| [Pair](SignedPressurePair.lean) | Two completed Grams, cyclic trace equality, common positive square root |
| [Amount](SignedPressureAmount.lean) | Smooth row norm, retained spin and color count, extensive estimate |

The final declaration is `XuGap.MagneticGrid.SignedCell.smooth_pressure`.
It uses the matching smooth family with both plaquette caps, straight
link comparison, wave and graph bounds. The measured one-box family,
full link supports, integrated trajectory and continuum gap remain open.
No new independent review or grade change is claimed.

## Reproduction

Use [the pinned toolchain](../MagneticGrid/README.md#reproduction),
Git objects and Python 3.12 or later. From the repository root use
a fresh destination.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/SignedPressure/verify.py"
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

The default rebuilds the transitive closure of 615 donor modules
before the new modules. The optional argument
`--donors /path/to/objects` on the second invocation accepts only
the complete set of donor objects with the pinned aggregate digest.
The tree under that path must match the module names. The driver
resolves donor sources from the pinned Git tree in both modes.
Use the default when those exact objects are unavailable.

## Author replay

Lean 4.19.0 commit `6caaee842e94`, Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`, Python 3.13.
The author used `--donors` with the 607 pinned objects and eight compiled
modules of [the free angle replay](../FreeAngle/README.md).
Both source traversals agreed. The five new modules and their joint
import were rebuilt with `-j1 --trust=0 -DwarningAsError=true`.
All 82 individual reports and 30 joint queries passed. A second
parse verified the exact names, axiom sets, reports and source bytes.
Only `propext`, `Classical.choice` and `Quot.sound` were permitted.

| SHA-256 | Digest |
|---|---|
| Manifest | `d98b31be11f2c546b74c45ee086add7fd1cb5308d72912d2f47c5af8ab9bc2d2` |
| Sources | `b10014390f20f770cab4eebda253f6855bc9c78224b4a88b54da2d8fa94fba6e` |
| Author audit | `c1755fe925fba6584078b9e4d0a53fee3d6815b4910dfa615cbca4abeee703ce` |
| Donor sources | `4cbc1ec669376cc81ed21aca362932b341af059562da6a930de60d30d85eae85` |
| Donor objects | `e628a0ca3645b8aded80a7538f8bf7dcf4428653d0b98661e512ab205bcee1f5` |
