# Immutable inputs and reproduction

The new branch `local-1655-actual-weighted-contact-moments` has a single parent at the main input below. The ZIP receipt records the local commit, base, trees, hashes and incremental Git bundle. The receipt lives outside the commit it identifies. All relative project references in this lane use the declared main. No changes to earlier packets, shared paths, ownership, grades or public services are part of this supplier.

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

The PF packet contains the pfaffian supplier at `b052ad2d600422a39d28ff89a068b74c13c8c0de`. [pins.json](pins.json) records each input ZIP digest and lane tree, main file digests, and the common dependency graph. The spectral packet and the integration packet share the exact support and PF suppliers. The reference-only table in the JSON records the decoded even, Cut, Cartan and odd comparison packets used to assess scope. None of these reference-only files is an import.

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

[replay.py](replay.py) expects the assembled project, the five exact packets in the table order as ZIP files or Base64, then the Lean 4.19 executable. It runs in a new temporary output directory with a controlled Lean path. It verifies the commit receipts, prior dependency pins, main files, original donor and port hashes when provided, the version and tracked package revisions. Local `#print axioms` checks are appended to temporary copies for theorems missing a source audit. Requests for the old `PFSlice` and `YMHook.lean.in` are unnecessary. Neither is imported here.

The exact command in this environment, after placing the assembled Lean 4.32 toolchain on the path with `source /tmp/ftboot/pfresume/env`, was

```sh
python3 -I -B -u replay.py /tmp/ftboot/project /tmp/contact/pf.b64.txt /tmp/contact/readback.b64.txt /tmp/int/s.b64.txt /tmp/int/readback.b64.txt /tmp/mom/sib18.txt /tmp/ftboot/lean-4.19.0-linux/bin/lean --donor /tmp/ftboot/donor --port /tmp/ftboot
```

The arguments are the assembled project, PF, moving contacts, support, integrated contacts, spectral mass and the 4.19 executable. ZIP files can replace their ASCII encodings. If replaying from the packet alone add `--base /path/to/pinned/main`. The run uses no network and creates fresh module objects. The donor and port paths turn on hash checks for their pinned files. The new code requires Lean 4.32 and imports the actual YM graph. Only the archived moving-row algebra is also tested in 4.19. No 4.19 compatibility claim is made for the new 4.32 modules.

## Source and review scope

The coordination snapshot fetched from main was
`22aa64fe8b6702c0fa248cc6e7ca98240ee12d14`. The research input remains
the declared main. The #1655 supplier is separate from the maintainer's
#1639 port and from any grading decision. The main conventions, catalog,
research index and the linked D11 texts are pinned by Git blob and SHA-256
in [pins.json](pins.json). The reference-only packets were checked by
decoding their Library transfers and inspecting their receipts and results.

* The even witness and Cut suppliers address finite positivity for the 36 even labels. Their conclusions do not give a scale for a lower bound.
* The odd Cartan supplier gives a strict gauge region and a charged-line reduction. Its kernel tests and a support-wide spectral lower premise remain distinct from the scalar gauge test. The odd reference, hard-group and open-row packets address portions of the marked analysis, without a lower-rate theorem used here.
* The selected fitted geometry comes from the original four-sign common family. The thermal comparison contributes only the explicit numerical delay onsets. Tail §3 uses a positive comparison parameter to bound a probability on tiles. Saturation sections 1–3 need only the untwisted clipped comparison, the pure event and (for low rows) F (21). No conditioned matched average, seed-free recurrence or owner integration work is included.

The following is independent **same-family AI review** for scope and errors.
It confers no grade and supplies no external human review.

* The calculation of the exceptional-event comparison in [Tail](Tail.md)
  was checked separately by the witness author. The check covered the
  $2n$ auxiliary geometry, independence only under the product comparison,
  the $bM_T<1$ case, the role of the untwisted remainder, and the 23-label
  restriction on the faster sector-relative conclusion. It also matched
  the target sign and natural powers in `weighted_moment`. The reviewer
  reissued the then-current nine event and bound theorem audits.
* The author of Tail checked [Saturation](Saturation.md) through S11,
  including the local cutoff commutator, both kernel projections, the
  source sign, remaining factors of $a$ and the neighboring-degree
  interpolation. The reviewer also checked S13, requested an explicit
  $j=h$ in the sector-relative statement and corrected the cited line
  ranges for S2. Those changes are included. The singular-stratum
  extension S14 implements the reviewer's marked-slot argument. The
  final formalization also includes the two later geometric-mean lemmas.
* The spectral bridge author independently checked the sorted omission
  proof with exact fractions and supplied the two-column Hadamard estimate
  and the adjacent-degree sharpness example. The witness author built
  independent symbolic AP blocks, clover, polar and contact tests. The
  Tail author reran both diagnostics. The primary calculation reviewed
  the signs, pin compatibility, column and trace powers, pressure
  hypotheses and exclusions, and replayed the combined imports from
  fresh module outputs.

The analytic steps are mathematical arguments conditional on the cited
source results. Compiler checks cover the finite theorem statements and
their hypotheses exactly. The replay audits all theorem declarations in
the five new modules and the nine imported spectral modules. Earlier
scope and dependencies are recorded in the imported packets, with
separate counts in the replay. It does not audit all declarations of
Mathlib or YM individually.

In a final read-only review the spectral bridge author also checked S14,
`geometric` and `adjacent`. In particular `supportSet` in `adjacent`
is the **closed** support and can include zero-density boundary points.
The theorem requires a nonnegative integrable function containing the
corrected density once, and a pointwise squared inequality against the
two weighted coefficients.

## Replay result

The combined command exited successfully in 8 minutes 31 seconds.
[replay.txt](replay.txt) records the exact input hashes and toolchain
versions. It lists 70 freshly compiled Lean 4.32 modules and 680 axiom
reports, including 37 theorems in this lane and 102 from the spectral
import closure. Only `propext`, `Classical.choice` and `Quot.sound`
occur in these reports. The extra Lean 4.19 run audited five archived
theorems with only `Quot.sound`. Both compilers used `-j1` and
`-DwarningAsError=true`. There are no new axioms, proof holes or
native decision shortcuts in the submitted modules.

The exact tests can also be rerun independently.

```sh
python3 -I -B moments_checks.py
python3 -I -B skew_checks.py
```

The first used SymPy 1.14.0 with Python 3.12.14. It tested 64 AP
momentum blocks across four side-two fields, the rank-loss convention,
the compact profile sum, signs, mass coefficients, spectator and
squared-error identities. The second used exact rational arithmetic,
16,580 subsets, 65 bordered Pfaffians, 195 column sums and 60 weighted
moment cells. These are finite checks. No quadrature is used to estimate
the original Haar probability of the bad event.
