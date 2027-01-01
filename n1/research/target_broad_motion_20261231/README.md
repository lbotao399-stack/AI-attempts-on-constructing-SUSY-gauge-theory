# Broad half-disjoined OS motions and global Spin(4) chart read in Lean 4.32

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang (guoshaoyang-pku) is the human operator. This Lean 4.32
package stacks on [#2421](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2421)
(`1ced3c650fba056e5f1b75d6c451a8aff4862e83`, `target_broad_os_core_20261231`,
itself stacked on [#2323](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2323)
`74e1b05831534453cc38c6ec24a9853fe744a163`), pulls the three
`ActualPrePoint{CanonicalPoints,Direction,ProfileRead}432` support
modules from [#2491](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2491)
(`290fcda4743ac066407fc8255e0bdca9d59d4e82`, `target_packet231_20261231`),
promotes the Packet 223 Broad Motion and Packet 230 Global Chart modules
(together with their local support and sibling modules) to a fully
kernel-replayed 18-module Lean 4.32 cluster (`TargetBroadMotion.*`),
and was verified and packaged with Gemini on `pro5kvrdma5`.

## Result

This package promotes the **18-module** `TargetBroadMotion` cluster
(Packet 223 Broad Motion + Packet 230 Global Chart + local upstream and
sibling modules) into a self-contained, fully `leanchecker --fresh`
replayed **103-module** Lean 4.32.0 closure (`19` local strict
`-DwarningAsError=true` modules including `Check.lean` + `57`
`research/` modules + `27` assembled `project/` modules; **no
`Paper.TargetTests`** in the closure):

1. **Finite partitions, arbitrary-word shift continuity, and compact word motion continuity (Packet 223)**:
   - [ActualHalfDisjoinedSmallWordContinuity432.lean](TargetBroadMotion/ActualHalfDisjoinedSmallWordContinuity432.lean)
     and
     [ActualHalfDisjoinedFinitePartition432.lean](TargetBroadMotion/ActualHalfDisjoinedFinitePartition432.lean):
     builds smooth compact-support cutoffs on finite ball unions
     (`finiteBallCutoff`) and multilinearity on separated compact sets
     (`multilinear_sets`).
   - [ActualHalfDisjoinedArbitraryWordContinuity432.lean](TargetBroadMotion/ActualHalfDisjoinedArbitraryWordContinuity432.lean):
     proves shift continuity of smeared correlations for every fixed
     compactly supported disjoint word (`arbitraryWordShiftTendsto`)
     from `SmearedLaws` and `InCells` bounds.
   - [ActualHalfDisjoinedWordMotionContinuity432.lean](TargetBroadMotion/ActualHalfDisjoinedWordMotionContinuity432.lean):
     proves diagonal and cross reflected-shift continuity on every
     `HalfDisjoined` word (`actualHalfCompactMotionTendsto`) from
     `PeriodicLaws` and pointwise limits on `Disjoined` words.
2. **Slab dyadic norm, pre-point heat/spatial core motions, and completed OS motions from periods (Packet 223)**:
   - [ActualSlabDyadicNorm432.lean](TargetBroadMotion/ActualSlabDyadicNorm432.lean),
     [ActualPrePointHeat432.lean](TargetBroadMotion/ActualPrePointHeat432.lean),
     [ActualHalfDisjoinedContinuity432.lean](TargetBroadMotion/ActualHalfDisjoinedContinuity432.lean),
     [ActualHalfDisjoinedSpatial432.lean](TargetBroadMotion/ActualHalfDisjoinedSpatial432.lean),
     [ActualPrePointCompleteMotion432.lean](TargetBroadMotion/ActualPrePointCompleteMotion432.lean),
     [ActualHalfDisjoinedCoreMotion432.lean](TargetBroadMotion/ActualHalfDisjoinedCoreMotion432.lean),
     and
     [ActualHalfDisjoinedCompletedMotion432.lean](TargetBroadMotion/ActualHalfDisjoinedCompletedMotion432.lean):
     establishes the dyadic moment bound (`dyadic_moment_root`),
     pre-point heat contraction semigroup (`actualShiftSemigroup`,
     `actualShiftContraction`), unitary spatial translation group
     (`actualHalfSpatialGroup`), and extension to commuting strongly
     continuous heat and spatial operator families on the completed
     Hilbert space (`actualCompleteStrongMotion`,
     `actualHalfCompletedMotions`).
   - [ActualHalfDisjoinedCompletedMotionFromPeriods432.lean](TargetBroadMotion/ActualHalfDisjoinedCompletedMotionFromPeriods432.lean):
     constructs the strongly continuous self-adjoint positive
     contraction heat semigroup `T : ℝ≥0 → H →L[ℂ] H` and commuting
     strongly continuous unitary spatial translation group
     `U : actualSpatialSub → H →L[ℂ] H` on a completed broad OS carrier
     directly from `PeriodicLaws` and dense Gram representation
     (`actualHalfCompletedMotionsFromPeriods`).
   - [ActualHalfDisjoinedRayScalars432.lean](TargetBroadMotion/ActualHalfDisjoinedRayScalars432.lean):
     sibling algebraic `(1, 1)` / `(1, i)` ray Hermitian scalar lemma
     (`actualHalfRayHermitianScalar`).
3. **Spin(4) chart patching, overlap uniqueness, tensor bumps, and global disjoined chart read (Packet 230)**:
   - [ActualPrePointKernelPatch432.lean](TargetBroadMotion/ActualPrePointKernelPatch432.lean),
     [ActualPrePointOverlap432.lean](TargetBroadMotion/ActualPrePointOverlap432.lean),
     [ActualPrePointTensorBump432.lean](TargetBroadMotion/ActualPrePointTensorBump432.lean),
     and
     [ActualPrePointCompactIntegrand432.lean](TargetBroadMotion/ActualPrePointCompactIntegrand432.lean):
     patches strict-time rotated kernels across explicit `Spin(4)`
     direction charts (`actualPatchedKernel`, `actualPatchedKernelSmooth`),
     proves approximate-identity chart overlap uniqueness
     (`actualChartOverlapFromReads`), constructs compact tensor bumps to
     recover smooth patched kernels from physical reads
     (`actualCompactTensorBump`, `actualPatchedKernelFromPhysicalReads`),
     and derives point values from selected integral reads
     (`actualPointValueFromSelectedIntegral`).
   - [ActualPrePointGlobalChartRead432.lean](TargetBroadMotion/ActualPrePointGlobalChartRead432.lean):
     upgrades local strict-time chart integral representations to global
     disjoined word reads (`actualGlobalChartRead`) and derives chart
     overlap agreement directly from full local reads
     (`actualOverlapFromFullLocalReads`).

| Module | Role | Checked headline theorems in `Check.lean` | Declarations in `declarations.tsv` |
| --- | --- | --- | ---: |
| [ActualHalfDisjoinedFinitePartition432.lean](TargetBroadMotion/ActualHalfDisjoinedFinitePartition432.lean) | Target 1 (Packet 223) | `finiteBallCutoff`, `multilinear_sets` (2) | 5 |
| [ActualHalfDisjoinedArbitraryWordContinuity432.lean](TargetBroadMotion/ActualHalfDisjoinedArbitraryWordContinuity432.lean) | Target 2 (Packet 223) | `arbitraryWordShiftTendsto` (1) | 3 |
| [ActualHalfDisjoinedWordMotionContinuity432.lean](TargetBroadMotion/ActualHalfDisjoinedWordMotionContinuity432.lean) | Target 3 (Packet 223) | `actualHalfCompactMotionTendsto` (1) | 7 |
| [ActualHalfDisjoinedCompletedMotionFromPeriods432.lean](TargetBroadMotion/ActualHalfDisjoinedCompletedMotionFromPeriods432.lean) | Target 4 (Packet 223) | `actualHalfCompletedMotionsFromPeriods` (1) | 1 |
| [ActualPrePointGlobalChartRead432.lean](TargetBroadMotion/ActualPrePointGlobalChartRead432.lean) | Target 5 (Packet 230) | `actualGlobalChartRead`, `actualOverlapFromFullLocalReads` (2) | 8 |
| [ActualHalfDisjoinedRayScalars432.lean](TargetBroadMotion/ActualHalfDisjoinedRayScalars432.lean) | Sibling (Packet 223) | `actualHalfRayHermitianScalar` (1) | 1 |
| [ActualPrePointCompactIntegrand432.lean](TargetBroadMotion/ActualPrePointCompactIntegrand432.lean) | Upstream (Packet 230) | `actualPointValueFromSelectedIntegral` (1) | 4 |
| [ActualPrePointKernelPatch432.lean](TargetBroadMotion/ActualPrePointKernelPatch432.lean) | Upstream (Packet 230) | `actualPatchedKernelSmooth` (1) | 12 |
| [ActualPrePointTensorBump432.lean](TargetBroadMotion/ActualPrePointTensorBump432.lean) | Upstream (Packet 230) | `actualPatchedKernelFromPhysicalReads` (1) | 2 |
| [ActualHalfDisjoinedCompletedMotion432.lean](TargetBroadMotion/ActualHalfDisjoinedCompletedMotion432.lean) | Support (Packet 223) | imported by `ActualHalfDisjoinedWordMotionContinuity432`, `ActualHalfDisjoinedCompletedMotionFromPeriods432` | 1 |
| [ActualHalfDisjoinedContinuity432.lean](TargetBroadMotion/ActualHalfDisjoinedContinuity432.lean) | Support (Packet 223) | imported by `ActualHalfDisjoinedSpatial432` | 3 |
| [ActualHalfDisjoinedCoreMotion432.lean](TargetBroadMotion/ActualHalfDisjoinedCoreMotion432.lean) | Support (Packet 223) | imported by `ActualHalfDisjoinedCompletedMotion432` | 8 |
| [ActualHalfDisjoinedSmallWordContinuity432.lean](TargetBroadMotion/ActualHalfDisjoinedSmallWordContinuity432.lean) | Support (Packet 223) | imported by `ActualHalfDisjoinedFinitePartition432` | 5 |
| [ActualHalfDisjoinedSpatial432.lean](TargetBroadMotion/ActualHalfDisjoinedSpatial432.lean) | Support (Packet 223) | imported by `ActualHalfDisjoinedCoreMotion432` | 2 |
| [ActualPrePointCompleteMotion432.lean](TargetBroadMotion/ActualPrePointCompleteMotion432.lean) | Support (Packet 223) | imported by `ActualHalfDisjoinedCoreMotion432` | 3 |
| [ActualPrePointHeat432.lean](TargetBroadMotion/ActualPrePointHeat432.lean) | Support (Packet 223) | imported by `ActualHalfDisjoinedContinuity432` | 5 |
| [ActualPrePointOverlap432.lean](TargetBroadMotion/ActualPrePointOverlap432.lean) | Support (Packet 230) | imported by `ActualPrePointTensorBump432` | 1 |
| [ActualSlabDyadicNorm432.lean](TargetBroadMotion/ActualSlabDyadicNorm432.lean) | Support (Packet 223) | imported by `ActualPrePointHeat432` | 5 |

See the [external client](Check.lean) for the exact **11** checked
headline theorem signatures (zero weakening) and
[declarations.tsv](declarations.tsv) for all **76** exported
declarations checked for axioms.

### Scope and limitations

This package proves **conditional** structural results, promoting the
Packet 223 Broad Motion and Packet 230 Global Chart modules (and their
local support and sibling modules) from uncompiled drafts to fully
kernel-replayed Lean 4.32 modules. It makes **no claim** of an
unconditional construction, completion of
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639),
mass gap, score change, or acceptance ledger update. In particular:

- All broad shift-continuity, word-motion, and completed heat/spatial
  operator results are conditional on the explicit `SmearedLaws`,
  `InCells` bounds, `PeriodicLaws`, pointwise limits on `Disjoined`
  words, and dense Gram representation hypotheses supplied to each
  theorem.
- All `Spin(4)` chart-patching, overlap-uniqueness, and global
  disjoined read results are conditional on the explicit strict-time
  smoothness (`ContDiffOn ℝ ∞`), local strict-time integral read
  (`localRead`), and `SmearedLaws` hypotheses supplied to each theorem.

## Reproduce

This package stacks on
[#2421](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2421)
(`1ced3c650fba056e5f1b75d6c451a8aff4862e83`, itself stacked on
[#2323](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2323)
`74e1b05831534453cc38c6ec24a9853fe744a163`) and uses the frozen adjoint
overlap project from
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
(`42f7a7c53f36b457914ee117de7a1a465633b998`, upstream chiral repo
`986dd35e0c0c930b90b0cd5886fb066ff7126be0`). Following the split-commit
`git archive` precedent (no foreign PR files copied into this branch),
the 57 `research/` entries pinned in [upstream.tsv](upstream.tsv) are
extracted from two commits:

- `1ced3c650fba056e5f1b75d6c451a8aff4862e83` (`#2421`, sitting on `#2323`):
  **46** `target_reconstruction_20261230` modules (`42`
  `TargetReconstruction.*`, `3` `SchwartzKernel.*`, `1`
  `XuGap.OriginalU05OSCompletion851`) plus **8** `TargetBroadOSCore.*`
  modules (`54` modules total).
- `290fcda4743ac066407fc8255e0bdca9d59d4e82` (`#2491`,
  `target_packet231_20261231`): **3** `ActualPrePoint*432` modules
  (`ActualPrePointCanonicalPoints432.lean`,
  `ActualPrePointDirection432.lean`,
  `ActualPrePointProfileRead432.lean`).

From the repository root with those commits fetched, use Bash and a fresh
scratch directory. Set `MATH` to a Mathlib checkout at
`81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256
`015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`) with
its binary cache (`lake exe cache get`). Set `LEAN` to the absolute path
to Lean 4.32.0 (`8c9756b28d64`) with `leanchecker` alongside it.

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_broad_motion_20261231"
scratch="$(mktemp -d)"
mkdir "$scratch/research"
git archive 1ced3c650fba056e5f1b75d6c451a8aff4862e83 \
  n1/research/target_reconstruction_20261230 |
  tar -xf - -C "$scratch/research"
git archive 1ced3c650fba056e5f1b75d6c451a8aff4862e83:n1/research/target_broad_os_core_20261231 \
  TargetBroadOSCore |
  tar -xf - -C "$scratch/research"
git archive 290fcda4743ac066407fc8255e0bdca9d59d4e82:n1/research/target_packet231_20261231 \
  ActualPrePointCanonicalPoints432.lean \
  ActualPrePointDirection432.lean \
  ActualPrePointProfileRead432.lean |
  tar -xf - -C "$scratch/research"
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research "$scratch/research"
python3 -IB -W error "$pkg/verify.py" --project project --research "$scratch/research" \
  --mathlib "$MATH" --lean "$LEAN" --jobs 160 --out exact176
```

For full transitive `--fresh` kernel replay in a single run, pass
`--out proof176 --fresh`.

### Verified receipts

[verify.py](verify.py) hashes the [local inventory](SHA256SUMS)
(`MANIFEST` SHA256
`e92147e65f1d0bc26328f0143b95cfbac2cb44198ad210a2006854a9fe0a0f7e`) and
[84 upstream inputs](upstream.tsv) (`57` `research/` modules: `42`
`TargetReconstruction.*`, `3` `SchwartzKernel.*`, `1`
`XuGap.OriginalU05OSCompletion851`, `8` `TargetBroadOSCore.*`, and `3`
`ActualPrePoint*432`; plus `27` assembled `project/` modules: `10`
`Paper.*` and `17` `YM.*`; **no `Paper.TargetTests`** in the closure),
checks the exact **103-module** self-contained from-source root closure
of `Check`, and compiles every module in a fresh output directory with
`LEAN_ABORT_ON_PANIC=1`, `lean -j1 --trust=0`, `-DautoImplicit=false` on
`Paper.*`/`YM.*`, and `-DwarningAsError=true` on all 19 local modules
(the 18 `TargetBroadMotion.*` modules and `Check`).

- **Inventory**: **103-module** self-contained from-source closure
  (`19` local = `18` `TargetBroadMotion.*` + `Check`, `57` `research/`,
  and `27` `project/`; **no `Paper.TargetTests`**), **11 client
  `example` type checks** in [Check.lean](Check.lean), **76/76 axiom
  queries** in [declarations.tsv](declarations.tsv) strictly within
  `{propext, Classical.choice, Quot.sound}`, and
  `LEAN_ABORT_ON_PANIC=1` on every single module.
- **Stock build (`exact176`)**: passed in `4:44.61` wall clock
  (`--jobs 160` on `pro5kvrdma5`, exit 0, local replay PASS, zero
  panics/errors/sorries; `exact176/SHA256SUMS` SHA256
  `8a5a137587d6ac5ca9cd6376973f40d530d6d6c1e5412e4beb03615a328290b1`).
- **Standalone `--fresh` kernel replay (`kernel-exact176`)**:
  `leanchecker -v --fresh Check` with `LEAN_ABORT_ON_PANIC=1` passed in
  `20:12.04` wall clock (exit 0, `replaying Check with --fresh`, zero
  `PANIC`/`error:`/`sorry`; `RECEIPT` SHA256
  `b5a16ad3a16ddee10de9a63ba4dd17d2924fd5b0278a835125caf2cf5c50182e`,
  `Check.olean` SHA256
  `ad97213059dfc0f8e7fa9c38f732c8b0f2b3ecd78c128e203e8f2a7fb877f086`).
- **Full from-source build + `--fresh` kernel replay (`proof176 --fresh`)**:
  rebuilt all 103 modules from source with `LEAN_ABORT_ON_PANIC=1` and
  ran `leanchecker -v --fresh Check` in `24:08.15` wall clock
  (`--jobs 160`, exit 0, zero panics/errors/sorries).
- **Object equivalence**: all **19/19** local `.olean` objects and all
  **103/103** closure `.olean` objects matched byte-for-byte between
  `exact176` and `proof176`:
  - `Check.olean` `ad97213059dfc0f8e7fa9c38f732c8b0f2b3ecd78c128e203e8f2a7fb877f086`
  - `TargetBroadMotion/ActualHalfDisjoinedArbitraryWordContinuity432.olean` `a7eb973e73643fd8376a675aaa2002f39a69b783e06876200b709a617fa2ba3c`
  - `TargetBroadMotion/ActualHalfDisjoinedCompletedMotion432.olean` `a6f79e477de3a3c9b401fea373ea2e3d5dd1f9a79c971c09fb84163b6027f940`
  - `TargetBroadMotion/ActualHalfDisjoinedCompletedMotionFromPeriods432.olean` `e5685a8e9f0b3ab6fdb9089fb2ca097095179704339579b004066b062ad2b751`
  - `TargetBroadMotion/ActualHalfDisjoinedContinuity432.olean` `92a38999d2b0b140119313ddd94f64391dbbad20f4ab628de071fdd9e4947a71`
  - `TargetBroadMotion/ActualHalfDisjoinedCoreMotion432.olean` `1055ae389c937cf13a14cee5df33c99ea08d49c0bcb926c31a7d44b09583fa6e`
  - `TargetBroadMotion/ActualHalfDisjoinedFinitePartition432.olean` `e877bfb914bb2502fe48d907ea85dbf96a53e75cf25dc136272e925645086a66`
  - `TargetBroadMotion/ActualHalfDisjoinedRayScalars432.olean` `c374fb2c54f77433195ab0b564b4721e19240e385df51a3bfc2a64328f24dc16`
  - `TargetBroadMotion/ActualHalfDisjoinedSmallWordContinuity432.olean` `5321c157e16ddb2d5e5bf07291fe2af5cdd0d30563ddd889d3dbaf7ef9e1a7f1`
  - `TargetBroadMotion/ActualHalfDisjoinedSpatial432.olean` `422e39b11c72457233cdd2cc0d75cb089bd11de30e93b4cfe968e269de03b3e4`
  - `TargetBroadMotion/ActualHalfDisjoinedWordMotionContinuity432.olean` `6d4db16d56712c984b3bc242d8ad50e01a9de4eb70a439eb33f5530497d5a7cd`
  - `TargetBroadMotion/ActualPrePointCompactIntegrand432.olean` `255d9a5e64dfb9f571d0459ce191ccb20e6e744fbc3891bf0e7c378f200a7821`
  - `TargetBroadMotion/ActualPrePointCompleteMotion432.olean` `5b57bd5807049ae42963eab51b53c829dc09614b3c4a2992081f9ebc58fe2f33`
  - `TargetBroadMotion/ActualPrePointGlobalChartRead432.olean` `93fc4aa4a2fe785f41f66eb05ee9b62705fe4e50a8a30adfb5910f6fa5676a55`
  - `TargetBroadMotion/ActualPrePointHeat432.olean` `3e0c668fab39d1261fe85bbf8f64d4998ee5c381952441f744bc7cfb4a636ae5`
  - `TargetBroadMotion/ActualPrePointKernelPatch432.olean` `dd1b9bf31fb2dba79b02a8646426f14cecc518f638ade4db8868f87d2cb36638`
  - `TargetBroadMotion/ActualPrePointOverlap432.olean` `f54f2411cf49328f657cc3d1582d763d2dcc0c17b06cf9b397fd9152a991f1f0`
  - `TargetBroadMotion/ActualPrePointTensorBump432.olean` `3c6d7351de3e446ceaba914a19e319b919dff5696451671a94cc7e3979ac4fcd`
  - `TargetBroadMotion/ActualSlabDyadicNorm432.olean` `967e583862d2dd3820ee1c192b1781754b8a081a5502973178350fa5e32df713`
