# Immutable inputs and reproduction

The new branch `local-1655-actual-opening-complement-coverage` has a single parent at the main input below. The ZIP receipt records the local commit, base, trees, hashes and incremental Git bundle. The receipt lives outside the commit it identifies. All relative project references in this lane use the declared main. No changes to earlier packets, shared paths, ownership, grades or public services are part of this supplier.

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

[replay.py](replay.py) expects the assembled project, the eight exact packets in the table order as ZIP files or Base64, then the Lean 4.19 executable. It runs in a new temporary output directory with a controlled Lean path. It verifies the commit receipts, prior dependency pins, main files, original donor and port hashes when provided, the version and tracked package revisions. Local `#print axioms` checks are appended to temporary copies for theorems missing a source audit. Requests for the old `PFSlice` and `YMHook.lean.in` are unnecessary. Neither is imported here.

The exact command in this environment, after placing the assembled Lean 4.32 toolchain on the path with `source /tmp/ftboot/pfresume/env`, was

```sh
python3 -I -B -u replay.py /tmp/ftboot/project /tmp/contact/pf.b64.txt /tmp/contact/readback.b64.txt /tmp/int/s.b64.txt /tmp/int/readback.b64.txt /tmp/mom/sib18.txt /tmp/mom/readback.b64.txt /tmp/higher/readback.b64.txt /tmp/opening/readback.b64.txt /tmp/ftboot/lean-4.19.0-linux/bin/lean --donor /tmp/ftboot/donor --port /tmp/ftboot
```

The arguments are the assembled project, PF, moving contacts, support, integrated contacts, spectral mass, weighted moments, higher budget, one-link opening and the 4.19 executable. ZIP files can replace their ASCII encodings. If replaying from the packet alone add `--base /path/to/pinned/main`. The run uses no network and creates fresh module objects. The donor and port paths turn on hash checks for their pinned files. The new code requires Lean 4.32 and imports the actual YM graph. Only the archived moving-row algebra is also tested in 4.19. No 4.19 compatibility claim is made for the new 4.32 modules.

## Source map and audit

The read-only coordination snapshot was `4ec2067ae929cc6d6afc113a77720cc219719e1e`. The November priority, coordination, conventions, catalog, index and live issues #1655, #907 and #1639 were checked. The main source references below use the pinned parent, independent of that newer coordination read. The earlier assembly and source review of the frozen port were reused.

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

[replay.txt](replay.txt) records the complete 11m23s supplier replay.
It verified 52 main source files, the eight packet digests, shared
pins, 13 client base hashes, 42 donor, two port and 42 assembled
hashes and the nine dependency pins. Python was 3.12.14 with
SymPy 1.14.0. The new modules and archived suppliers compiled
from source in one fresh temporary directory over the staged YM
and Mathlib objects. Lean 4.32.0 with `-j1 -DwarningAsError=true`
compiled 78 modules, scanning 789 theorem or lemma declarations
and 796 axiom reports. The additional archived Lean 4.19 check
reported five. Only `propext`, `Classical.choice` and `Quot.sound`
occurred. All 39 local theorems are listed individually in the log.
No new axiom, proof placeholder or native decision oracle is used.

### Formal interfaces in namespace `Complement1655`

* [Checker.lean](Checker.lean) imports `Response`. For a donor
  `WilsonFrame`, `folded_shifts` verifies the hypotheses from
  off-diagonal two-sublattice blocks with lower block adjoint to
  upper, and pairwise shift distances at most $1/3$. At zero
  phase these are exactly the blocks in (B2) in the parity basis,
  by the two-point Fourier transform on the wave index. At fixed
  $A_0$ the distance is $O(\epsilon)$. Different axes need not
  commute. `checker_folded` proves the actual half-overlap is a
  star projection with nullity 12 and complementary nullity 12 on
  a 24-dimensional fiber. With the same Clifford action and grading,
  `checker_detuned` places twelve **squared** heights in each
  of the two end intervals of width $768\delta^2<1/2$ under
  step bound $\delta$ and endpoint safety. `checker_detuned_safe`
  supplies safety when $\delta\le 1/3328$. The symbol point at
  zero is auxiliary. The AP momenta, evenness gain (B4),
  lattice-to-block identification and the eight complex resonant
  slots at the physical detuning are paper arguments.
* [Payment.lean](Payment.lean) imports `Coverage` and `Response`.
  `filling` proves the finite extremal step of (P3) given the
  reflected score and interface inequalities. `incidence` and
  `rare` prove the joint generating function and tail bound for
  the corrected `gaugeDensity` under `linkHaar`. Take $x_i$
  equal to $x$ times the hit indicator, $d=px$ and
  $L=(1+x)^{\gamma m}$. The indicator products are bounded
  measurable, hence integrable against the gauge density.
* `clip_event` proves the unnormalized exceptional-set estimate
  with $r=w^j g_0 H_j$ and $v=(w\beta)^{2j}g_0 C_0(u)^2$.
  `first_event` takes $p=w g_0 H_1$, $r=w^2 g_0 H_2$ and
  the $j=2$ choice of $v$, bounding the first moment by the
  geometric mean with the whole vacuum. Its hypothesis uses
  `Opening1655.pay`, the actual oriented spectral coefficient
  times the density. The sharper restricted vacuum in (P2)
  is on paper. `payment` combines the event estimate with a
  capped finite family of Haar-preserving images. The vacuum
  input is `Gauge1655.HaarLaw` for the empty ordinary and equation
  lists and spectator one. The output uses the norm of coefficient
  zero of that integrated polynomial. Measurability of the ordered
  products follows from continuous singular values on the support
  and zero extension after weighting. Multiplicities and signs
  follow from the pinned spectral mass input.
* For (K1) use the same finite transport principle
  `Opening1655.transport` with the two maps of Collective §1,
  $q_\pm$ both equal to `pay` at $h=0$, $B=2$ and starting
  integrand $e^{cN^2}\mathbf1_{\mathcal R} g_0 H_j$.
  The two image weights have the required total cap at every
  endpoint. These substitutions, the two Haar maps, (K2)–(K10),
  local coercivity, contour and Fourier estimates, actual link
  events, pressure comparison and the final restricted coverage
  criterion are mathematical arguments outside Lean. None is
  inferred from a finite example.

### Exact checks and review

Run from this directory, adding `--base /path/to/pinned/main` if
outside the working tree.

```sh
python3 -I -B verify.py > checks.txt
```

[verify.py](verify.py) verifies the main and [additional comparison](precedents.json)
hashes, checks the two module hashes and audit names against the
replay log, and runs each script separately with `python3 -I -B`.
[checks.txt](checks.txt) includes SHA-256 and actual output.
The symbol certificate uses integer arithmetic, including rational
trigonometric enclosures. Separate exact checks cover the two
soft orientations, Weyl and color contractions, the projection
series, 1,536 actual positive faces including 672 seam faces,
the alternating loop derivatives including both derivatives in
(K9), 30,948 strict reflection cuts, the shared-link and cyclic
prediction traps, 512 noncommuting tree-coordinate examples and
5,000 rational slot and compression inequalities. The finite
quaternion subgroup checks only coordinate inversion and counting.
No finite group replaces physical Haar in the estimates.

Renko6626 is the human operator. The primary OpenAI Codex lane
derived Rough, Payment and Collective, wrote the payment module
and joint checks, ran the full build and assembled this packet.
The parent task requests GPT-6.3-Astra Ultra. The additional AI
lanes inherited the configured model and reasoning setting.
The runtime exposes Codex and the GPT-6 family here, without
independent attestation of the deployment suffix. These are
same-family adversarial reviews, independent of the respective
derivations.

* The folded-block Lean author reviewed (B4)–(B9), (R2)–(R12),
  (K1)–(K10), the seam conventions, hard compression trace and
  tree transport. This led to the distinction between a common
  axial parameter and actual cycle holonomies. The reviewer
  re-ran `bloch_checks.py`, `coercivity_checks.py` and
  `rough_checks.py` with `python3 -I -B`.
* The Bloch author checked the local first derivative, both
  orientations, tied lines, Wilson polynomial remainder,
  singleton grid and (C9)–(C10) against Q and O, re-ran
  `coercivity_checks.py` and supplied independent loop and
  collective curvature checks in `rough_checks.py`.
* The local response author reviewed (P1)–(P9) and (K1)–(K10),
  including the translated tree prescription, hard inverse
  square tail, $L/4$ exponent, $k<2j$ case, normalizations
  and pressure range. The shared-link countercheck led to an
  explicit choice of exterior marks for general pairs of planes.
  The reviewer ran `lean --stdin -j1 -DwarningAsError=true`
  with all six payment audits on the staged objects, ran
  `rough_checks.py` and checked finite reflections, tree maps
  and rational products independently. Both reviews of Collective
  used blob `116e1f7cbb9b94b19cb60bff5e4e2adca5a6f912`,
  followed only by a counting-exponent clarification and punctuation.

The full replay and exact checks above are the reproducible evidence.
The earlier low-pair score fails on (R1) despite a uniform loop
frame and a positive sum of first responses. A direct supremum
norm estimate for the hard inverse in the log variation would
also lose powers of $N$. The normalized trace argument in
Collective §2 is needed. The global estimate remains open.
