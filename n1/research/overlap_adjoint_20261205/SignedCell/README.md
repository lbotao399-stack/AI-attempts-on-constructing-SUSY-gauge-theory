# Signed transport and occupied Gram bounds

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C17, Xu U03–U04.
Li Botao, operator. OpenAI Codex GPT-6 /root, derivation and replay,
30 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3518492c72dfc216510ae240ce2298cc3451d766).
[Calculation, constants and hypotheses](../overlap_signed_cell_dec30.md).

| Lean source | Checked statement |
|---|---|
| [Sites](SignedCellSites.lean) | Fine sites, integer displacements, rectangular row and column bounds |
| [Transport](SignedCellTransport.lean) | Lift with the actual deck character, ordered paths and plaquette error |
| [Product](SignedCellProduct.lean) | Absolute convolution, Fourier product and four-dimensional sum |
| [Adjoint](SignedCellAdjoint.lean) | Adjoint, occupied row and both completed Gram errors |
| [Strip](SignedCellStrip.lean) | Analytic continuation of the free matrix inverse with uniform constants |
| [Inverse](SignedCellInverse.lean) | Weighted Neumann inverse and a common smallness threshold |
| [Compression](SignedCellCompression.lean) | Real-momentum frame bound, two spectral exclusions and inverse on the occupied space |
| [Chirality](SignedCellChirality.lean) | Completion on an exact target projection and strict positivity of its Gram determinant |
| [Synthesis](SignedCellSynthesis.lean) | Exact Fourier coefficients and analytic norm from row and column moments |
| [Projector](SignedCellProjector.lean) | Actual fine signed spectral projection on the multiscale cell |
| [Coarse](SignedCellCoarse.lean) | Coarse winding and comparison with the actual straight fine segment |
| [Pair](SignedCellPair.lean) | Opposite occupied signs on the two lattices and physical chirality |
| [Row](SignedCellRow.lean) | Chiral rows, graph perturbation and scale-independent choice of constants |
| [Grams](SignedCellGrams.lean) | Both weighted resolvents and the inverse on the physical occupied space |
| [Tree](SignedCellTree.lean) | Ternary paths, contact normalization and the measured box estimate |
| [Stencil](SignedCellStencil.lean) | Four centered boxes, translated offsets, strip and exact carries |
| [Column](SignedCellColumn.lean) | Smooth column bounds in both directions and the wave perturbation |

The Gram comparison assumes a free frame, loop and link bounds
and a small incoming graph. The band estimates use the native
smooth projection family. The measured tree estimate is separate.
The endpoint weights do not establish the connected read-set estimates.
The interacting hierarchy and physical mass gap remain open.
No new independent review or grade claim.

## Reproduction

Use [the pinned toolchain](../MagneticGrid/README.md#reproduction),
Git objects and Python 3.12 or later. From the repository root use
a fresh destination.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/SignedCell/verify.py"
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

The default rebuilds the transitive closure of 590 donor modules
before the new modules. The optional argument
`--donors /path/to/objects` on the second invocation accepts only
the complete set of donor objects with the pinned aggregate digest.
The tree under that path must match the module names. The driver
resolves donor sources from the pinned Git tree in both modes.
Use the default when those exact objects are unavailable.

## Author replay

Lean 4.19.0 commit `6caaee842e94`, Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`, Python 3.13.
The second invocation used `--donors`. Of the 590 donor objects,
548 came from earlier builds and 42 were rebuilt in preparation.
The two source traversals agreed. Lean rebuilt the 17 new modules
and their joint import with `-j1 --trust=0 -DwarningAsError=true`.
All 556 declaration reports and 30 joint queries passed.
A second parse found 15 declarations using no axioms, six using
only `propext`, one using only `Quot.sound`, seven using both,
and 527 using both together with `Classical.choice`.
All repeated reports agreed.

| SHA-256 | Digest |
|---|---|
| Manifest | `fd05a6d9f4e14e27dddb6d9b33726dd8ec6a8350893414afac1bf76cb0cf6ab0` |
| Sources | `db2a4ac2db7d25495763c56a557bb50582bdf1f590e61bbc7a8f67865a32d970` |
| Author audit | `a0744a512e73bed3197a9f05d27d931d220f6fb40580aeebbbf7e9d22c1b3961` |
| Donor sources | `be8663468eabbac82dacd123b84bae0ac7ca3dc86557bd712bc45c909612fdbe` |
| Donor objects | `d675c1134ad1b33f3bfa4280c7945d89a48df0a1f77608264cc83049b07878e3` |
