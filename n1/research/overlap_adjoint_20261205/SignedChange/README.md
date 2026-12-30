# Spin signs and the occupied determinant on common fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Li Botao, operator. OpenAI Codex GPT-6 /root, 30 December 2026 UTC.
Adjoint overlap C16–C17, Xu U03–U04 and U16.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/49cdb6d6257a9a17110e5b8d2d4a21ad40a9c213).
[Derivation and constants](../overlap_signed_change_dec30.md).

| Lean source | Statement |
|---|---|
| [Log](SignedChangeLog.lean) | Difference of the two ray operators and the logarithms with an exponential factor at each endpoint |
| [Sign](SignedChangeSign.lean) | Directed path disagreement, grouping of winding terms and the sign series |
| [Frame](SignedChangeFrame.lean) | Diagonal unitary covariance and the signed spectral projection |
| [Deck](SignedChangeDeck.lean) | Integer shortest lifts and the same spin frame on coarse and fine edges |
| [Pair](SignedChangePair.lean) | Fine projection, coarse complement and full support of the smooth row |
| [Gram](SignedChangeGram.lean) | Chiral transfer and completed Grams with a separate bound on the change of graph |
| [Spin](SignedChangeSpin.lean) | Remote gauge perturbations and the retained trace for two spin choices |
| [Scale](SignedChangeScale.lean) | Summable four-volume bound, vanishing total error and products |
| [Law](SignedChangeLaw.lean) | Exact normalized comparison retaining common zeros and both denominators |
| [Continuity](SignedChangeContinuity.lean) | Continuity from the actual link variables through projection and determinant |
| [Regular](SignedChangeRegular.lean) | Common adjacent fields, compact simultaneous regular domain and positive Haar mass |
| [History](SignedChangeHistory.lean) | Normalized products at arbitrary finite depth with a common integrable weight |

In `XuGap.MagneticGrid.SignedCell`, see `PairData.remote`,
`PairData.spin_pressure`, `smooth_signed_change`, `smooth_history`
and `smooth_Haar_history`. The two history statements set the incoming
graph to zero at each step. They give no identification with the full
renormalization group trajectory, rough histories, marked sources or
the physical gap. No grade change or independent review is claimed.

## Reproduction

Use [the pinned toolchain](../MagneticGrid/README.md#reproduction),
Git objects and Python 3.12 or later. From the repository root use
a fresh destination.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/SignedChange/verify.py"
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

The default rebuilds the transitive closure of 620 donor modules
before the new modules. The optional argument
`--donors /path/to/objects` on the second invocation accepts only
the complete set of donor objects with the pinned aggregate digest.
The tree under that path must match the module names. The driver
resolves donor sources from the pinned Git tree in both modes.
Use the default when those exact objects are unavailable.

## Author replay

Lean 4.19.0 commit `6caaee842e94`, Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`, Python 3.13.
The author used `--donors` with the 615 pinned objects and five compiled
modules of [the signed pressure replay](../SignedPressure/README.md).
Both source traversals agreed. The twelve new modules and their joint
import were rebuilt with `-j1 --trust=0 -DwarningAsError=true`.
All 224 individual reports and 50 joint queries passed. A second
parse verified the exact names, axiom sets, reports and source bytes.
Only `propext`, `Classical.choice` and `Quot.sound` were permitted.

| SHA-256 | Digest |
|---|---|
| Manifest | `b4ca589fe6b7915e5100683a2b03ae130fe6cb471a2fe98dad856b12955d56e4` |
| Sources | `53220c5feadf9094c4e13f22c7f2b9603e088520f0163e68c32c91cfd69eea78` |
| Author audit | `07c693cc13c11e49675d83eb9508b3590d4e1dd74e6773bc29ecf6b39396a754` |
| Donor sources | `c1d0719a0a9e0b3b486f50044e13722d161cf60834fb134d11155a308f9c0210` |
| Donor objects | `4773bd36a01abfd1b60cf799a8bd2752428d5f28604729f9007478720a6f6c03` |
