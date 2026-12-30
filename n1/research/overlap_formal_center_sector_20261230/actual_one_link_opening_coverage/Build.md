# Immutable inputs and reproduction

The new branch `local-1655-actual-one-link-opening-coverage` has a single parent at the main input below. The ZIP receipt records the local commit, base, trees, hashes and incremental Git bundle. The receipt lives outside the commit it identifies. All relative project references in this lane use the declared main. No changes to earlier packets, shared paths, ownership, grades or public services are part of this supplier.

| Input | Commit | Tree |
|---|---|---|
| [Main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d) | `2132234d97c878a75827fbc268fe8642d228f42d` | `967f700802ecee881992ac170871f40dbf43e6eb` |
| [Frozen port](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal) | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | `e8df6fc3b0e18f4d3445a6c61b0649a72366b286` |
| [November donor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0) | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | `91795db484ac3175bc4de69403ee9ddd356db381` |
| [PF client Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-16374ea1fd34819190d3acae3b570cbe_ac4d8ffdf50881918bae4c0128691740/download) | `e3e62d0e2ee696eaca6c353433b8f178c23ff52a` | `f5989d6302e7c8907ecfb4755ef3afe4f1668192` |
| [Moving contacts Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-54ac939de4108191ad070d04ce4052cb_ac4d8ffdf50881918bae4c0128691740/download) | `db304286e4aee88ccf2dcbe86e4de706653d35c0` | `1bdc6014e6443c686cb7e1a25f63cb226f0ab7fa` |
| [Support transport Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-c4c47cd35ef08191823ae4e851a23366_ac4d8ffdf50881918bae4c0128691740/download) | `cf6cf904524f4c7c78e0d26bf306c64240abc48e` | `4b3d7a17fd5ce55edce35cd0fb8b154d993f412f` |
| [Contact integral Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-546196e01ba081918e17d479dbc1d5ba_ac4d8ffdf50881918bae4c0128691740/download) | `7ffe0f82ca6d2f6b31e2874357b1a18f927b5274` | `953a44a624e435ca0fd88f32d986eb11a158c845` |
| [Spectral mass Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-2f6e8bff88188191a35753c7560711b3_ac4d8ffdf50881918bae4c0128691740/download) | `863ebcae41a0d6cfca0b2ce6a9da2fa39205e1bf` | `cf5f9f3c9258391259804355c492962335cecb8a` |
| [Weighted moments Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-6139ddeef67081919e4e20fe10740a4c_ac4d8ffdf50881918bae4c0128691740/download) | `7ee01532cbae1dd07158ccf0e82a0d19b193ae15` | `fc95c7850005aae22a719efc0716e10046629134` |
| [Higher budget Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-ac3999632078819188c2ca1dc7d99e65_ac4d8ffdf50881918bae4c0128691740/download) | `16d3c3388c4ee82517a573a7b65eded3f7df2d18` | `8ea561a0221479414238b1dbaf20d68d44b36fc5` |

The PF packet contains the pfaffian supplier at `b052ad2d600422a39d28ff89a068b74c13c8c0de`. [pins.json](pins.json) records each input ZIP digest and lane tree, main file digests, and the common dependency graph. The spectral packet and the integration packet share the exact support and PF suppliers. The reference-only table in the JSON includes the low-rank pressure, low-list and first-quartet papers plus prior comparison pins inherited from the weighted moments packet. None of these reference-only files is an import.

## Local preparation

The disposable assembly from the earlier lane is reused. Its source-only Git tree excludes `.lake` and contains 16,547 files, `c7e69ac4ebaedb01cbee8e89bdcf4886e12ee671`. Recreate it outside the main working tree with the following commands, with `REPO` pointing to a clone having the frozen port. Set the official Linux Lean 4.32.0 distribution first on PATH and keep the Lean 4.19.0 binary separately.

```sh
git init -q donor
git -C donor fetch --depth 1 --no-tags https://github.com/yang-mills-group/OpenAI-chiral-20261115.git 986dd35e0c0c930b90b0cd5886fb066ff7126be0
git -C donor checkout --detach FETCH_HEAD
git -C "$REPO" archive f16318c1a7f9c442db24e901d70bd5e6a54a14a5 formal | tar -xf -
python3 -I formal/port.py assemble donor project
cd project
```

Use the PF packet's `RUN.md` shallow Git checkout recipe for the nine pinned packages, preserving the manifest. Its SHA-256 is `357c14078b3355546494d9a1b9a48fc3759fd2ccc15d0adb9ca59a1ac7a83826`. The local disposable build reused the prior algebra objects and built the missing measure, functional calculus and YM dependencies from source. The official Mathlib cache was unavailable here. No new dependency revisions were selected. These combined targets suffice to reproduce the staged builds.

```sh
LEAN_NUM_THREADS=4 lake build Mathlib.Data.Matrix.Mul Mathlib.Data.Fintype.Powerset \
 Mathlib.LinearAlgebra.Matrix.Defs Mathlib.Algebra.Module.LinearMap.Defs \
 Mathlib.Data.Nat.Factorial.Basic Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Finset.Basic \
 Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Complex.Basic Mathlib.Tactic.Ring \
 Mathlib.LinearAlgebra.Matrix.Notation Mathlib.Tactic.FinCases \
 Mathlib.Algebra.Polynomial.Roots Mathlib.Algebra.Polynomial.Eval.Coeff
LEAN_NUM_THREADS=4 lake build Mathlib.MeasureTheory.Integral.Bochner.Basic
LEAN_NUM_THREADS=4 lake build Mathlib.MeasureTheory.Measure.Haar.Basic Mathlib.MeasureTheory.Integral.Bochner.Set
LEAN_NUM_THREADS=3 lake build YM.CF.Fock.Laplace YM.CF.Lattice.Slow YM.CF.Lattice.Overlap YM.CF.Lattice.Anti YM.CF.Matter.Mass
LEAN_NUM_THREADS=3 lake build Mathlib.Analysis.Matrix.Order Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
LEAN_NUM_THREADS=3 lake build YM.CF.Fock.PfMinor
```

## Replay

[replay.py](replay.py) expects the assembled project, the seven exact packets in the table order as ZIP files or Base64, then the Lean 4.19 executable. It runs in a new temporary output directory with a controlled Lean path. It verifies the commit receipts, prior dependency pins, main files, original donor and port hashes when provided, the version and tracked package revisions. Local `#print axioms` checks are appended to temporary copies for theorems missing a source audit. Requests for the old `PFSlice` and `YMHook.lean.in` are unnecessary. Neither is imported here.

The exact command in this environment, after placing the assembled Lean 4.32 toolchain on the path with `source /tmp/ftboot/pfresume/env`, was

```sh
python3 -I -B -u replay.py /tmp/ftboot/project /tmp/contact/pf.b64.txt /tmp/contact/readback.b64.txt /tmp/int/s.b64.txt /tmp/int/readback.b64.txt /tmp/mom/sib18.txt /tmp/mom/readback.b64.txt /tmp/higher/readback.b64.txt /tmp/ftboot/lean-4.19.0-linux/bin/lean --donor /tmp/ftboot/donor --port /tmp/ftboot
```

The arguments are the assembled project, PF, moving contacts, support, integrated contacts, spectral mass, weighted moments, higher budget and the 4.19 executable. ZIP files can replace their ASCII encodings. If replaying from the packet alone add `--base /path/to/pinned/main`. The run uses no network and creates fresh module objects. The donor and port paths turn on hash checks for their pinned files. The new code requires Lean 4.32 and imports the actual YM graph. Only the archived moving-row algebra is also tested in 4.19. No 4.19 compatibility claim is made for the new 4.32 modules.

## Verification and source map

This packet uses the original main as its sole parent. The live
coordination read was at `d85021a1fe4344f06e069443df0526125c2e65bb`.
Issues #1655 and #907, #1639 and its frozen README and claims,
the November priority, conventions, coordination, catalog and
research index were consulted. No integration or review action on
these external records was taken. The relevant references in
`pins.json` include Q under `references.first_quartet_integral`.
The supplementary [precedents](precedents.json) pin the thermal flat
and resonance comparisons and marked-locality input of Flat and Local.
The separate `resonant_reference` supplier
`1832ef3d89f4c1c3a53a1c5d8dcdbd9709096aa1`, checked for scope,
addresses seven nontrivial fluxes with four transverse variations.
The present chart is at zero flux. Q (L1), (A2)–(A3), O (O3)–(O13)
and their hypotheses are the specific local inputs. The physical
interpretation and fitted onsets also use F and the M/Tail sources
named in the README. There is no transfer from a conditioned signed
exterior average.

The November donor
[WilsonFrame](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L20-L48)
specifies the signed translations, Clifford action and grading.
Lines 199–217 give `gap` under the pairwise switch hypothesis
and `bounded`. At adjoint cap $1/60$ the squared gap lower bound
is $1-30/60=1/2$ and the operator bound is $13$.
[Series](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Series.lean#L24-L75)
defines `polarity` and `Safe`, requiring self-adjointness, norm
at most $16$ and squared gap $1/2$. The [half-overlap](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52)
uses this polarity. The checked graph supplies these declarations
through the frozen assembly with the real adjoint and four AP signs,
including `pauli_safe` on the actual corrected support. None of
these hypotheses gives a lower bound on the massless overlap itself.

The [replay log](replay.txt) was produced in 9 minutes with Python
3.12.14, SymPy 1.14.0, Lean 4.32.0, `-j1 -DwarningAsError=true`.
It verifies 49 main file hashes and the seven receipts, shared pins,
13 PF base checks, 42 donor, two port and 42 assembled hashes,
plus nine pinned dependencies. The six predecessor ZIPs used by O
agree with this build. The assembly's prebuilt YM and mathlib objects
are reused. All 76 supplied modules are freshly elaborated in a
temporary directory. There are 750 theorem and lemma declarations,
28 new, and 757 axiom reports, including extra named declarations
in the earlier suppliers. The observed dependencies are confined to
`propext`, `Classical.choice` and `Quot.sound`. Five additional
archived moving-row theorems passed on 4.19. No new axiom or
placeholder is used.

### New interfaces in namespace `Opening1655`

[Response.lean](Response.lean) proves a finite rank statement
for a trial subspace and specializes it to the old kernel of the
actual $D$. `response_rank` bounds its complex dimension by the
number of new modes with squared height at most $r$, including ties,
if the squared change on this kernel is bounded by $r$ times the
input squared norm. `response_witness` identifies an upper arc
when the kernel strictly shrinks and $r<1$. `response_residual` gives,
with $q'$ the new zero-pair count,
$$
 (\dim\ker D-\dim\ker D')(1-r)^{L+1} c_{q'}(U')
       \le 4r R_L(U',q') \qquad(0\le r<1)
$$
using O's exact filtered coefficient. This is a consequence of the
response condition. It does not posit that the kernel must shrink.

`overlap_hs` proves $2\|D'-D\|_{\rm HS}^2\le\|H'_W-H_W\|_{\rm HS}^2$
and `response_of_hs` proves the response condition when the right
side is at most $2r$. For the paper translation to link chords,
when $N\ge4$ every directed hop occupies a separate site block.
Each spin projector has rank two. For fundamental chord $\delta_e$
the relative quaternion has real part $1-\delta_e^2/2$, so the
adjoint rotation contributes $8\delta_e^2(1-\delta_e^2/4)$ in
squared Hilbert–Schmidt norm. Counting two directions gives
$\|\Delta H_W\|_{\rm HS}^2=32\sum_e\delta_e^2(1-\delta_e^2/4)$.
Thus $r=16\sum_e\delta_e^2(1-\delta_e^2/4)$ suffices. The stronger
local trial estimates in Local are analytic. The HS estimate alone
loses their volume factors.

[Coverage.lean](Coverage.lean) uses the actual
`Gauge1655.HaarLaw` for the empty source polynomial, supplied
by `Gauge1655.originalIntegral` with two empty lists and constant
spectator one. `pay_law` proves integrability and identifies the
integral of $g_B c_h$ with the coefficient norm for every degree.
`shift_preserves` handles fixed componentwise left multiplications.
`transport` pays a finite sum after Haar-preserving measurable
bijections with an endpoint cap. `packing` gains the number of
disjoint successful images. These do not require positive vacuum
mass. The tree-coordinate equivalence, angular bounds, counting
of boxes and insertion into these hypotheses are paper steps.

## Exact tests and independent scope review

The [diagnostic log](checks.txt) records the three commands run
in this directory.

```sh
python3 -I -B flat_checks.py
python3 -I -B local_checks.py
python3 -I -B tube_checks.py
```

The checks include the free four-spin determinant, soft power,
radial cutoff and three finite products with rational enclosures,
512 charged blocks, the two-site face exception, the six-link
constant, three singular and nonsingular rescalings, Haar Jacobian,
radial powers, Wilson coefficient, disjoint grids, and recovery of
192 and 9,216 corrected plaquettes on the tested slices. They are
finite tests of the algebra and conventions. None proves asymptotic
probability claims.

The human operator is Renko6626. The primary Codex calculation covers
the chart, hard determinant stability, integrated proof, the
`Coverage` module, tube checks and full replay. Same-family Codex AI
subagents separately contributed and reviewed the following parts.

* The response author independently checked Tube §§1–2 and Local,
  including the Hilbert–Schmidt coefficient, rank leakage, effective
  chart dimension and wrap concentration. The response module
  was compiled separately and again inside the full replay.
* The flat-spectrum author reviewed Tube §§1–5 and the coverage
  interface. This review distinguished the whole-law payment
  in Lean from the restricted one on paper and supplied the
  normalization sharpening (T14) using the two pressure bounds.
* The local-response author independently checked Flat and Tube,
  including the angular constant, the actual Haar change of
  variables and the scope of the restricted failure. The review
  led to the explicit conditions on the deeper shell, based gauge
  variables and pressure onsets.

These are AI reviews of the mathematical scope, with no independent
model-family acceptance implied. The earlier failed shortcut was to
compare the hard log determinants directly by the smallest unselected
height. This loses a factor $N$ in the inverse and the trace term
then incurs a volume loss. The restricted Fourier inverse and
symmetry of the trace in (T1)–(T2) are needed. The one-link coverage
attempt itself fails on the chart as quantified in Tube §3. Claims
about typical delocalization or failure of global (O9) would require
additional measure estimates.
