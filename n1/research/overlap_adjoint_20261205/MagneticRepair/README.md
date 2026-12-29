# Fixed first-fit lists for the magnetic lift

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, C16–C17, Xu U14–U16.
Li Botao, operator. OpenAI Codex GPT-6 /root, author and replay,
29 December 2026 UTC. [Proof](../overlap_magnetic_repair_dec29.md).
[Input 953e1c88](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/953e1c88fb66a36c0d3bf277df2e40d42eef8581).
No independent grading of this extension.

| Modules | Checked content |
|---|---|
| [Center](NetCenter.lean), [box](NetBox.lean), [parallel edges](NetParallel.lean) | Native SU(2) antipodes, low-dimensional retention, uniqueness of all assigned links in a passing orbit |
| [Order](NetPick.lean), [net](NetCover.lean), [tests](NetTests.lean) | One fixed finite list, literal first success, identity default and transport of all truth values |
| [Choice](NetSelect.lean), [square](NetSquare.lean), [Borel tests](NetBorel.lean) | Original and inherited links, endpoint cost, four-bond error and measurability |
| [Passes](NetPass.lean), [deck](NetDeck.lean), [frames](NetFrames.lean) | Induction through a list of forward assignments, integer magnetic cocycle, product Haar |
| [Joint](NetJoint.lean) | Gauge and deck covariance and the whole `completeRepairRead` with the original tag and priority integrals |

Choose the same list on both regulators before fitting. The Lean
hypothesis `eligible` requires the radius restriction and a boundary
fit on failed cells. The discrete extension and subdivision argument
in §3 of the proof is written mathematics. The formal list theorem
allows arbitrary shared records fulfilling that hypothesis. The
read identity transports every occurrence of the site frame.
The physical integrated estimates and final sector construction remain open.

## Reproduction

Use Python 3.12 or later, Git with the input commit available, and
the [pinned Xu environment](../MagneticGrid/README.md#reproduction).
The only required Lean library beyond the toolchain is Mathlib with
its dependencies. Run from the repository root.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/MagneticRepair/verify.py"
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

## Author replay

With Python 3.13, Lean 4.19.0 commit `6caaee842e94` and Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`, the source traversals
matched. All 46 upstream and 13 new modules were rebuilt with
`-j1 -DwarningAsError=true --trust=0`. The 301 upstream and 101
new reports used only subsets of `propext`, `Classical.choice` and
`Quot.sound`. A final import repeated four reports for
`rectangular_deck`, `actual_read`, `recover_first` and `square_from_fit`.

| SHA-256 | Digest |
|---|---|
| Manifest | `46432981cdcdc25d4c7158c6085103a45ed1a87c939cb783e7114c3ae0426815` |
| Sources | `b1f33ed0cf5ff3d2b02e4d36bf6a5a2ebc7e52629e50c9f738463d3c696e79c1` |
| Audit including joint | `b869de4df3469ff1cd558c44d036918ebec9dfc8bddbfd290c7493b40f66d9bb` |
