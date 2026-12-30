# Immutable inputs and reproduction

The new branch `local-1655-actual-opening-mode-weighted-arrays` has a single parent at the main input below. The ZIP receipt records the local commit, base, trees, hashes and incremental Git bundle. The receipt lives outside the commit it identifies. All relative project references in this lane use the declared main. No changes to earlier packets, shared paths, ownership, grades or public services are part of this supplier.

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
| [One-link opening Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-349b62d84404819184ec638d4472ac99_ac4d8ffdf50881918bae4c0128691740/download) | `f307b2962259547cec44d6081b84733c9f452b2d` | `f7a44ae1017f2696a3aa2ac0e1ace452e59814a8` |
| [Opening complement Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-42e3aa5035e08191ad7cbf7724ce3493_ac4d8ffdf50881918bae4c0128691740/download) | `cc1a98cb0bf3acd4e94a3350f78aa874ed9bbe9c` | `5fb42bccd64fc6401741084a69fedae7a01eff4c` |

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

[replay.py](replay.py) expects the assembled project, the nine exact packets in the table order as ZIP files or Base64, then the Lean 4.19 executable. It runs in a new temporary output directory with a controlled Lean path. It verifies the commit receipts, prior dependency pins, main files, original donor and port hashes when provided, the version and tracked package revisions. Local `#print axioms` checks are appended to temporary copies for theorems missing a source audit. Requests for the old `PFSlice` and `YMHook.lean.in` are unnecessary. Neither is imported here.

The exact command in this environment, after placing the assembled Lean 4.32 toolchain on the path with `source /tmp/ftboot/pfresume/env`, was

```sh
python3 -I -B -u replay.py /tmp/ftboot/project /tmp/contact/pf.b64.txt /tmp/contact/readback.b64.txt /tmp/int/s.b64.txt /tmp/int/readback.b64.txt /tmp/mom/sib18.txt /tmp/mom/readback.b64.txt /tmp/higher/readback.b64.txt /tmp/opening/readback.b64.txt /tmp/complement/readback.b64.txt /tmp/ftboot/lean-4.19.0-linux/bin/lean --donor /tmp/ftboot/donor --port /tmp/ftboot
```

The arguments are the assembled project, PF, moving contacts, support, integrated contacts, spectral mass, weighted moments, higher budget, one-link opening, opening complement and the 4.19 executable. ZIP files can replace their ASCII encodings. If replaying from the packet alone add `--base /path/to/pinned/main`. The run uses no network and creates fresh module objects. The donor and port paths turn on hash checks for their pinned files. The new code requires Lean 4.32 and imports the actual YM graph. Only the archived moving-row algebra is also tested in 4.19. No 4.19 compatibility claim is made for the new 4.32 modules.

## Source map and audit

The read-only coordination snapshot was `2cdc8e8e4586dc96575e3bcca84f90811a6603f5`. The November priority, coordination, conventions, catalog, index and live issues #1655, #907 and #1639 were checked. The main source references below use the pinned parent, independent of that newer coordination read. The earlier assembly and source review of the frozen port were reused.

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

[replay.txt](replay.txt) records the complete 10m16s supplier replay.
It verified 56 main source files, the nine packet digests, shared
pins, 13 client base hashes, 42 donor, two port and 42 assembled
hashes and the nine dependency pins. Python was 3.12.14 with
SymPy 1.14.0. The new modules and archived suppliers compiled
from source in one fresh temporary directory over the staged YM
and Mathlib objects. Lean 4.32.0 with `-j1 -DwarningAsError=true`
compiled 80 modules, scanning 831 theorem or lemma declarations
and 838 axiom reports. The additional archived Lean 4.19 check
reported five. Only `propext`, `Classical.choice` and `Quot.sound`
occurred. All 42 local theorems are listed individually in the log.
No new axiom, proof placeholder or native decision oracle is used.

### Analytic inputs

Use Q, the [first quartet Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-b9a88c8551f08191b3a2e173f469c75b_ac4d8ffdf50881918bae4c0128691740/download),
commit `4f99f0a73f2802cf541fdeafbdfb56ce7f72b9bf`,
ZIP SHA-256 `efae8ae36f8c382575d3ce61802965cdfbc54e3579455bd75bc734be3f8b51f2`.
We used `local.md` (L1)–(L5) for complementary projection
coordinates, paired lines, weighted parallel transport and the
local block estimates, and `averages.md` for variable collars,
fixed-order jets and interval averaging. This paper input is
separate from the nine imports. O denotes the higher budget
packet's `Opening.md`, in particular (O1), sections 3–5 and (O8)–(O9).
P denotes the opening complement packet's `Payment.md`, especially
(P9). RM calls that same packet C. See also the pinned
[local Wilson form](../../overlap_adjoint_20261205/plaquette_low_mode_count.md#L11-L35)
and the localization and response papers here for their detailed
dependencies. No comparison between independent gauge and
determinant laws is used.

### Formal interfaces in namespace `Array1655`

[ArrayFrame.lean](ArrayFrame.lean) imports `Response`. In
`pauli_array` the vectors are on `Model N` for
`(rotated axes U).overlap` with the actual adjoint and signs.
Write $E$ for the squared Hilbert norm. Given a uniform adjoint
face cap $0\le\epsilon\le1/60$, $E(Dv)\le t^2E(v)$ and a
finite family $P$ of positive-axis paths of length at most $R$
whose translates of a site set $A$ cover each site at most $m$
times, Lean proves
$$
 |P|\,E(\mathbf1_A v)
 \le [2m+2|P| R^2(28t^2+60\epsilon)]E(v).
$$
This includes path transport, the Wilson norm bound seven, the
polar identity, the factor from the half normalization and
normality. For example, taking coordinate paths to all offsets
in a box of side $k\le N$ gives $|P|=k^4$, $R=4(k-1)$ and
$m$ at most the largest occupancy in a translated reflected box.
The latter choice of paths is a paper specialization.

`weighted_array` replaces the gradient estimate by
$28 E(Dv)+2\sum_x p(x)\|v(x)\|^2$ under the adjoint cap $1/60$,
$0\le p\le1$ and $1-\operatorname{diag}(p)\le H^2$.
The last operator comparison is a hypothesis, supplied on paper
by (2) of the local Wilson form for the nearby curvature potential.
The square comparison in this proof requires no commutation
of the potential with the Wilson matrix. This finite energy
argument and the local fourth-power proof in [Localize](Localize.md)
are separate results.

[ArrayTilt.lean](ArrayTilt.lean) imports `Payment`. The first two
theorems prove the inclusive cumulative cap and the competing
mass estimate of Tilt §3. `finite_links`, `shift_integral` and
`tilt` use the actual product `linkHaar N` on `Bkg N`. The
translations may depend on a continuously distributed auxiliary
parameter in an s-finite measure space. Product integrability in
both coordinates is explicit. The physical conclusion uses
`Gauge1655.HaarLaw` with empty lists and spectator one, even side,
positive spacing, symmetric faces and the ordered spectral data.
The result bounds the integral by a constant times
$\|[m^0]Z\|+\int r\,dU$ for the same integrated polynomial.

To specialize `tilt` in Tilt (M10), use as its starter `p`
the score $A r$ divided by the comparison constant, and as
its endpoint integrand
$\mathbf1_{\mathcal A_i}(h_i^{-1}U')b'_i(U')p(U')$ with $p$
now as in (M1). Use `inverse_cap` at each endpoint with
$x_i=b'_i(U')p(U')$. The multiplier `D` is $C q(1+M)$.
For (A6) change the allocation and use cap one. `absorb`
performs the residual rearrangement, and `first` proves the
integrated square-root bound from the pointwise paired estimate,
nonnegativity and integrability. Its pointwise input for the low
event uses $H_1^2=c_0H_2$ with the event and gauge factors.
The spectral identifications, measurable choices, domination
and tilt hypotheses, including (M3)–(M9), are paper calculations.
The local analytic kernel estimates, RM and the physical
applications are also outside this elaboration.

### Exact checks and review

Run from this directory, adding `--base /path/to/pinned/main` if
outside the working tree.

```sh
python3 -I -B verify.py > checks.txt
```

[verify.py](verify.py) verifies the source hashes and compares the
two new module hashes and audit names to the replay log. It runs
[localization](localize_checks.py), [paired responses](mass_checks.py)
and [tilt](tilt_checks.py) separately with `python3 -I -B`.
[checks.txt](checks.txt) records hashes and outputs. Tests include
noncommuting digital path swaps, the two orientations at ties
and zeros, weighted dyadic sums, Schur updates, the zero endpoint
with unequal graph norms, cochain derivatives, cumulative caps,
clipped traces and buffered selection. Negative tests cover a
misordered dilation, counting only strict competitors, omitting
window enlargement and using an unbuffered mask. The finite
translation test checks only the reindexing of correlated
weights. The physical law always uses product Haar.

Renko6626 is the human operator. The primary OpenAI Codex lane
derived Tilt and Applications, wrote the tilt module and checks,
ran the full replay, checked the block equations and assembled
the packet. The parent requested GPT-6.3-Astra Ultra. The settings
were inherited unchanged. The runtime exposes Codex and the
GPT-6 family without independently attesting the deployment suffix.
These are same-family AI reviews, independent of the respective
derivations.

* The ArrayFrame author checked Tilt against Q, O and P, including
  the separate dilation estimates, ties, the cubic volume and the
  $5/2$ exponent. The reviewer checked (A1)–(A4) including the
  Wilson factor $-1/4$, and (A5)–(A7) at blob
  `34f67871ca5342aa7d703748802e94b6062fa968`, using the mass
  and tilt scripts and independent rational singular-basis, mask
  and window checks. The reviews led to explicit measurability,
  fixed-side and uniform absorption qualifiers.
* The Localize author checked RM's simultaneous masks, moment
  estimate, response comparison and separated-scale example,
  including four additional noncommuting Schur tests and the
  mass and localization scripts. The RM author checked the
  principal planes, orientation and convolution in Localize,
  catching an interchanged off-diagonal pair. The proof now
  writes the two block equations explicitly. The corrected
  `Localize.md` has SHA-256
  `afbb290d8025c3fad988c7b0d37c2446e96db523fcf52e71f036501e298357ae`.
  The localization tests check both orientations.
* The RM author also checked (A5)–(A8) at blob
  `4a654e4c34df4fdb95dff2bd4759a3069da8fbe4`, with 495 rational
  window and clipping checks. This led to the explicit removal
  of zero-weight marks before (A8)'s inverse-tail application.
