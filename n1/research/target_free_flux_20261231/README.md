# Actual free-field supercurrent conservation, Wick/T/Z registration, and local flux

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang (guoshaoyang-pku) is the human operator. This Lean 4.32
package promotes the 10-module `TargetFreeFlux.ActualFree*432` cluster —
8 modules from Packet 232
([#2373](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2373),
`929a10552e5d1527523e9645c8b1f40e4bba912a`) and 2 modules from
Packet 227
([#2363](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2363),
`55770a83acc06af8b9fde211c965696eaa2e2a3b`) — together with its
self-contained 28-module `research/` dependency closure (`21`
`ChargeCalibration.*` + `6` `TargetFreeFlux.*` support + `GoT.Defs`)
from uncompiled drafts into a fully kernel-replayed Lean 4.32.0
closure related to the free-field calibration branch of
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639).
Verified and packaged with Gemini on `pro5kvrdma3`/`pro5kvrdma4`.

## Result

This package promotes all 10 `TargetFreeFlux.ActualFree*432` modules
over their self-contained 28-module `research/` support closure into a
fully verified and `leanchecker --fresh` replayed **39-module**
Lean 4.32.0 closure (`11` local strict `-DwarningAsError=true` modules
including `Check.lean` + `28` upstream `research/` modules + `0`
`project/` modules; **no `Paper.TargetTests`** in the closure;
`LEAN_ABORT_ON_PANIC=1` on every single module):

### Packet 227 (2 modules)

1. **`TargetFreeFlux.ActualFreeCliffordRows432`**
   ([TargetFreeFlux/ActualFreeCliffordRows432.lean](TargetFreeFlux/ActualFreeCliffordRows432.lean)):
   factors the first supercurrent divergence operator `Sfirst` into
   Maxwell and Bianchi rows (`Sfirst_factor`, `Sfirst_zero`) and proves
   the algebraic literal supercurrent divergence vanishing identity
   (`literal_S_divergence`).
2. **`TargetFreeFlux.ActualFreeChargeRows432`**
   ([TargetFreeFlux/ActualFreeChargeRows432.lean](TargetFreeFlux/ActualFreeChargeRows432.lean)):
   factors curvature and spinor anticommutator rows modulo Bianchi and
   Dirac residuals (`curvAnti_factor`, `spinAnti_factor`) and establishes
   the literal free anticommutator identities
   (`literal_free_anticommutator_curv`,
   `literal_free_anticommutator_spin`).

### Packet 232 (8 modules)

3. **`TargetFreeFlux.ActualFreeSeparatedIBP432`**
   ([TargetFreeFlux/ActualFreeSeparatedIBP432.lean](TargetFreeFlux/ActualFreeSeparatedIBP432.lean)):
   proves separated-support integration by parts (`separated_IBP`,
   `difference_IBP`) and transfers derivative pairings against smooth
   off-diagonal kernels to the pair separation law
   (`derivative_difference_smear`).
4. **`TargetFreeFlux.ActualFreeWickKernelBind432`**
   ([TargetFreeFlux/ActualFreeWickKernelBind432.lean](TargetFreeFlux/ActualFreeWickKernelBind432.lean)):
   binds the free Wick recurrence on gluino and curvature tags to the
   explicit spinor and curvature propagators (`old_pair_color_sum`,
   `old_current_pair_recurrence`, `old_bilinear_pair`,
   `actual_free_B12_point`).
5. **`TargetFreeFlux.ActualFreeCovarianceDerivatives432`**
   ([TargetFreeFlux/ActualFreeCovarianceDerivatives432.lean](TargetFreeFlux/ActualFreeCovarianceDerivatives432.lean)):
   computes higher derivatives of the free scalar, curvature, and spinor
   kernels (`scalar_third`, `curvature_first`, `curvature_mirror`,
   `spinor_gradient`), verifies the free Maxwell and Bianchi kernel rows
   (`curvature_maxwell_row`, `curvature_bianchi_row`), and matches the
   angular physical stress tensor kernel to the Wick current
   (`angularT_eq_wick`).
6. **`TargetFreeFlux.ActualFreeTKernel432`**
   ([TargetFreeFlux/ActualFreeTKernel432.lean](TargetFreeFlux/ActualFreeTKernel432.lean)):
   evaluates the free `T`-kernel divergence (`oldTdiv_derivative`,
   `oldTdiv_spinor_only`, `oldTdiv_wick`) and binds the point raw
   `T`-pair moment (`actual_free_T_point`).
7. **`TargetFreeFlux.ActualFreeZRegistration432`**
   ([TargetFreeFlux/ActualFreeZRegistration432.lean](TargetFreeFlux/ActualFreeZRegistration432.lean)):
   registers the free bilinear `Z` reading against the reference value
   via the separated pair-kernel derivative
   (`freeZ_word_product`, `freeZ_word_difference`, `actual_free_Z`).
8. **`TargetFreeFlux.ActualFreeTRegistration432`**
   ([TargetFreeFlux/ActualFreeTRegistration432.lean](TargetFreeFlux/ActualFreeTRegistration432.lean)):
   computes the divergence of `physicalTKernel` (`physicalT_divergence`),
   expresses the smeared `T`-divergence word (`freeT_word_derivative`),
   and registers `F.readings.T = F.reference.T` (`actual_free_T`).
9. **`TargetFreeFlux.ActualFreeSConservation432`**
   ([TargetFreeFlux/ActualFreeSConservation432.lean](TargetFreeFlux/ActualFreeSConservation432.lean)):
   proves columnwise supercurrent conservation (`S_pair_column_zero`,
   `oldSTdiv_zero`, `physicalS_divergence`) and registers vanishing of
   the free supercurrent reading `F.readings.S = 0` (`actual_free_S`).
10. **`TargetFreeFlux.ActualFreeLocalFlux432`**
    ([TargetFreeFlux/ActualFreeLocalFlux432.lean](TargetFreeFlux/ActualFreeLocalFlux432.lean)):
    proves vanishing of the localized separated flux for divergence-free
    smooth kernels (`localFlux_zero`), linearity under test subtraction
    (`localFlux_sub`), and cutoff independence
    (`localFlux_cutoff_independent`).

| Module | Source Packet | Checked target theorems in `Check.lean` | Role |
| --- | --- | --- | --- |
| [TargetFreeFlux/ActualFreeCliffordRows432.lean](TargetFreeFlux/ActualFreeCliffordRows432.lean) | Packet 227 | `Sfirst_factor`, `Sfirst_zero`, `literal_S_divergence` (3 checks) | Clifford-row factorization of `Sfirst` into Maxwell/Bianchi rows and literal `S` divergence |
| [TargetFreeFlux/ActualFreeChargeRows432.lean](TargetFreeFlux/ActualFreeChargeRows432.lean) | Packet 227 | `curvAnti_factor`, `spinAnti_factor`, `literal_free_anticommutator_curv`, `literal_free_anticommutator_spin` (4 checks) | Free curvature/spinor charge anticommutator rows modulo Bianchi/Dirac equations |
| [TargetFreeFlux/ActualFreeSeparatedIBP432.lean](TargetFreeFlux/ActualFreeSeparatedIBP432.lean) | Packet 232 | `separated_IBP`, `difference_IBP`, `derivative_difference_smear` (3 checks) | Separated-support integration by parts and pair-separation derivative smearing |
| [TargetFreeFlux/ActualFreeWickKernelBind432.lean](TargetFreeFlux/ActualFreeWickKernelBind432.lean) | Packet 232 | `old_pair_color_sum`, `old_current_pair_recurrence`, `old_bilinear_pair`, `actual_free_B12_point` (4 checks) | Free Wick recurrence binding to curvature/spinor kernels and bilinear pair point raw moment |
| [TargetFreeFlux/ActualFreeCovarianceDerivatives432.lean](TargetFreeFlux/ActualFreeCovarianceDerivatives432.lean) | Packet 232 | `scalar_third`, `curvature_first`, `curvature_maxwell_row`, `curvature_bianchi_row`, `curvature_mirror`, `spinor_gradient`, `angularT_eq_wick` (7 checks) | Free Green/curvature/spinor covariance derivatives, Maxwell/Bianchi rows, and angular `T`-Wick match |
| [TargetFreeFlux/ActualFreeTKernel432.lean](TargetFreeFlux/ActualFreeTKernel432.lean) | Packet 232 | `oldTdiv_derivative`, `oldTdiv_spinor_only`, `oldTdiv_wick`, `actual_free_T_point` (4 checks) | Free `T`-kernel divergence reduction to `wickCurrent` and raw `T`-pair point identity |
| [TargetFreeFlux/ActualFreeZRegistration432.lean](TargetFreeFlux/ActualFreeZRegistration432.lean) | Packet 232 | `freeZ_word_product`, `freeZ_word_difference`, `actual_free_Z` (3 checks) | Free bilinear `Z` word evaluation and reference registration (`F.readings.Z = F.reference.Z`) |
| [TargetFreeFlux/ActualFreeTRegistration432.lean](TargetFreeFlux/ActualFreeTRegistration432.lean) | Packet 232 | `physicalT_divergence`, `freeT_word_derivative`, `actual_free_T` (3 checks) | Physical `T`-kernel divergence and reference registration (`F.readings.T = F.reference.T`) |
| [TargetFreeFlux/ActualFreeSConservation432.lean](TargetFreeFlux/ActualFreeSConservation432.lean) | Packet 232 | `S_pair_column_zero`, `oldSTdiv_zero`, `physicalS_divergence`, `actual_free_S` (4 checks) | Free supercurrent divergence cancellation and reading registration (`F.readings.S = 0`) |
| [TargetFreeFlux/ActualFreeLocalFlux432.lean](TargetFreeFlux/ActualFreeLocalFlux432.lean) | Packet 232 | `localFlux_zero`, `localFlux_sub`, `localFlux_cutoff_independent` (3 checks) | Localized separated free current flux vanishing and cutoff independence |

See the [external client](Check.lean) for all **38** checked headline
theorem signatures across the 10 target modules,
[declarations.tsv](declarations.tsv) for all **149** exported
declarations audited for axioms, and
[DIFF_SUMMARY.md](DIFF_SUMMARY.md) for the exact Lean 4.32 adaptation
summary against `origin/main` (exact theorem statements preserved with
zero weakening).

### Scope and limitations

This package proves **free-field** algebraic, Wick-contraction,
covariance-derivative, supercurrent-conservation, `T`/`Z`/`S` reading
registration, and localized separated-support flux identities for the
`TargetFreeFlux` / `ChargeCalibration` model. In particular:

- It covers **only** the free-field supercurrent conservation,
  Wick/`T`/`Z` registration, and local flux cutoff-independence results
  in Packets 227 and 232.
- It does **not** establish interacting Ward laws, non-Gaussian/interacting
  supercurrent conservation, an unconditional continuum construction,
  completion of
  [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639),
  a mass gap, any score change, or any acceptance ledger update.

## Reproduce

All 28 upstream `research/` dependencies (`21` `ChargeCalibration.*` +
`6` `TargetFreeFlux.*` support + `GoT.Defs`) are shipped directly under
[research/](research/) matching the exact paths and SHA-256 digests in
[upstream.tsv](upstream.tsv). The closure has **0** `project/`
dependencies (`Paper.*`/`YM.*`), so no external project clone is needed.

Set `MATH` to a Mathlib checkout at
`81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256
`015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`) with
its binary cache (`lake exe cache get`). Set `LEAN` to the absolute path
to Lean 4.32.0 (`8c9756b28d64`) with `leanchecker` alongside it.

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_free_flux_20261231"
scratch="$(mktemp -d)"
cd "$pkg"
shasum -a 256 -c SHA256SUMS
python3 -IB -W error verify.py --sources-only --research research
python3 -IB -W error verify.py --project "$scratch" --research research \
  --mathlib "$MATH" --lean "$LEAN" --jobs 160 --out "$scratch/exact173"
```

Note: `--project "$scratch"` satisfies `verify.py`'s CLI argument check
while reading 0 files from `--project` (all 28 rows in `upstream.tsv`
are `research/` modules). For full transitive `--fresh` kernel replay in
a single run, pass `--out "$scratch/proof173" --fresh`.

### Verified receipts

[verify.py](verify.py) (SHA256
`0ac44bd0cf196036450e6cf1133d156e7b057af27690819a138f4c43b9b48104`)
hashes the [local inventory](SHA256SUMS) (`MANIFEST` SHA256
`e6a42f2693a3a07b584cf2d1715b57336cc4c7acf54011fe2f8809b536b90643`) and
[28 upstream inputs](upstream.tsv) (`21` `ChargeCalibration.*` + `6`
`TargetFreeFlux.*` support + `GoT.Defs`; `0` `project/` modules; **no
`Paper.TargetTests`** in the closure), checks the exact **39-module**
self-contained from-source root closure of `Check`, and compiles every
module in a fresh output directory with `LEAN_ABORT_ON_PANIC=1`,
`lean -j1 --trust=0`, and `-DwarningAsError=true` on all 11 local
modules (`10` `TargetFreeFlux.ActualFree*432` + `Check`).

- **Inventory**: **39-module** self-contained from-source closure
  (`11` local strict `-DwarningAsError=true` + `28` upstream `research/`;
  no `Paper.TargetTests`), **38 client `example` type checks** in
  [Check.lean](Check.lean), **149/149 axiom queries** in
  [declarations.tsv](declarations.tsv) strictly within
  `{propext, Classical.choice, Quot.sound}`, and `LEAN_ABORT_ON_PANIC=1`
  on every single module.
- **Stock build (`exact173`)**: passed in `2:58.42` wall clock
  (`--jobs 160`, exit 0, local kernel replay PASS across all 10 local
  modules and `Check`, zero panics/errors/sorries; `exact173/SHA256SUMS`
  SHA256 `8b3bc9602f40f19088d0f2bc627c8f29bd828c98395967f76ba95f6ec770469f`).
- **Standalone `--fresh` kernel replay (`kernel-exact173`)**:
  `leanchecker -v --fresh Check` with `LEAN_ABORT_ON_PANIC=1` passed in
  `20:36.43` wall clock (exit 0, `replaying Check with --fresh`, zero
  `PANIC`/`error:`/`sorry`; `RECEIPT` SHA256
  `8ea14ec121a0361562077f3fdb3842a003f4481fdbf0c8f36c1f88aabe0aec37`,
  `Check.olean` SHA256
  `18d489eedd5128f1cb27b23ce44e81a4c7387c9e9d92059aa6323b5142dcf223`).
- **Full from-source build + `--fresh` kernel replay (`proof173 --fresh`)**:
  rebuilt all 39 modules from source with `LEAN_ABORT_ON_PANIC=1` and
  ran `leanchecker -v --fresh Check` in `22:45.26` wall clock
  (`--jobs 160`, exit 0, zero panics/errors/sorries; `proof173/SHA256SUMS`
  SHA256 `0a836b369ac80572c42cea99d9eff3d0e2e9e58f0c15304a672755b108e1a3b4`).
- **Object equivalence**: all **39/39** closure `.olean` objects
  (including all **11/11** local `.olean` objects) matched byte-for-byte
  between `exact173` and `proof173`:
  - `Check.olean`: `18d489eedd5128f1cb27b23ce44e81a4c7387c9e9d92059aa6323b5142dcf223`
  - `TargetFreeFlux/ActualFreeChargeRows432.olean`: `112cc741cb6b789421c85618c4f5f96e921f5f6ba1416b47dc49a37794c16f32`
  - `TargetFreeFlux/ActualFreeCliffordRows432.olean`: `a9675b76042814bd36728bc3ef764d4440ade6d756073c50bc5b93ee6a221295`
  - `TargetFreeFlux/ActualFreeCovarianceDerivatives432.olean`: `3d4dd751c7a3759479f4e902492a76898a67ca7c8a8ef71a23b9fb1cfae6ee5f`
  - `TargetFreeFlux/ActualFreeLocalFlux432.olean`: `2feed34685b995d2c0421df1807198a6bb4aa63bff76eb1b84f4c039fb4398fb`
  - `TargetFreeFlux/ActualFreeSConservation432.olean`: `2799bcffa5ad3cae503c24d0bfbecbb2d4411c764aeb04f78dfb7888d59bd207`
  - `TargetFreeFlux/ActualFreeSeparatedIBP432.olean`: `11682e3d8a6eb37eedaabe7c5ce5896b86011d84c8abc54532f705154701eeb9`
  - `TargetFreeFlux/ActualFreeTKernel432.olean`: `c558529cf25ad9ab3cf3532764577c9ef60732f49cfc967170999bb70e4c8c0a`
  - `TargetFreeFlux/ActualFreeTRegistration432.olean`: `fc96c4b1e9013ef22af04ad7d6ff66337f8b8eac6c71d3cf3cc45c399810a48a`
  - `TargetFreeFlux/ActualFreeWickKernelBind432.olean`: `0224ccd70ff7e0898053ac9ca2ced4d753b120a3407a758154b47d87ac14db4a`
  - `TargetFreeFlux/ActualFreeZRegistration432.olean`: `905bb564dc53b03d8eca1cfe617ae13901fd2bc5ea5c8a814729b286c35a031f`
