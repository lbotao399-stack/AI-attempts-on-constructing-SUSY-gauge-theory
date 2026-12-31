# Actual HardTwo parent flips, physical upper-read phase, and PrePoint null quotient in Lean 4.32

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang (guoshaoyang-pku) is the human operator. This Lean 4.32
package promotes the 14-module Packet 221 / Packet 231 / Packet 232
target cluster — spanning the HardTwo/MinPhysical chain (Packet 231,
[#2370](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2370)),
the physical half-word phase and upper-read pair identity (Packet 202 /
Packet 221, [#2354](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2354)),
and the PrePoint direction, quaternion reflection, canonical points,
profile read, and null-quotient chain (Packet 206 [#2328](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2328),
Packet 224 [#2360](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2360),
Packet 228 [#2364](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2364),
Packet 231 [#2370](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2370),
Packet 232 [#2373](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2373))
— together with its 4 QuickPack local support modules from uncompiled
drafts into a fully kernel-replayed Lean 4.32.0 closure over the frozen
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
project modules (`Paper.*`/`YM.*`) and the merged
[#2453](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2453)
`target_many_fields_20261231` ported `research/` closure. Verified and
packaged with Gemini on `pro5kvrdma5`/`pro5kvrdma4`.

## Result

This package promotes 14 local library modules (8 top target modules +
6 local support modules, including 4 QuickPack dependencies) into a
fully verified and `leanchecker --fresh` replayed **289-module**
Lean 4.32.0 closure (`15` local strict `-DwarningAsError=true` modules
including `Check.lean` + `181` reachable `research/` modules + `93`
assembled `project/` modules; **no `Paper.TargetTests`** in the
closure):

1. **Cluster 1 — HardTwo rotated parent and MinPhysical comparison/placement chain (Packet 231)**:
   - [ActualHardTwoSignedFiberFlip432.lean](ActualHardTwoSignedFiberFlip432.lean)
     (QuickPack dep) and
     [ActualHardTwoRotatedParent432.lean](ActualHardTwoRotatedParent432.lean):
     proves involutivity of the signed fiber flip and exact parent-flip
     covariance (`actualHardPositiveParentFlip`,
     `actualHardFlipLocalParent_covariant`).
   - [ActualMinPhysicalComparisonColumns432.lean](ActualMinPhysicalComparisonColumns432.lean):
     proves commutation of the ordered inverse
     (`actualMinOrderedInverseCommutes`) and intertwining of the
     current comparison matrix (`actualCurrentComparisonU_intertwines`).
   - [ActualMinPhysicalSignedPlacementAverage432.lean](ActualMinPhysicalSignedPlacementAverage432.lean):
     proves group-averaged orientation intertwining
     (`actualPhysicalOrientationAverage_intertwines`) and normalized
     right-inverse intertwining (`actualPhysicalNormalizedIntertwine`).
2. **Cluster 2 — Physical half-word phase and upper-read pair identity (Packet 202 / Packet 221)**:
   - [NativeCAR432.lean](NativeCAR432.lean),
     [ActualHeatHalfWord432.lean](ActualHeatHalfWord432.lean), and
     [NativeHalfWordBinding432.lean](NativeHalfWordBinding432.lean)
     (3 QuickPack deps, byte-for-byte identical to `origin/main`).
   - [ActualPhysicalHalfWordPhase432.lean](ActualPhysicalHalfWordPhase432.lean)
     (Packet 202, byte-for-byte identical): proves exact physical-native
     phase cancellation (`physical_native_phase`,
     `physical_phase_survives`).
   - [ActualPhysicalUpperRead432.lean](ActualPhysicalUpperRead432.lean)
     (Packet 221, byte-for-byte identical): proves the native physical
     upper/lower word pair identity (`native_physical_pair_word`) and
     its polynomial extension (`native_physical_pair_polynomial`).
3. **Cluster 3 — PrePoint direction, quaternion reflection, canonical points, profile read, and null quotient (Packets 206 / 224 / 228 / 231 / 232)**:
   - [ActualPrePointDirection432.lean](ActualPrePointDirection432.lean)
     (Packet 206): constructs a unitary spin frame separating distinct
     spacetime points by time coordinate (`actualDistinctTimeSpinFrame`).
   - [ActualPrePointQuaternionReflection432.lean](ActualPrePointQuaternionReflection432.lean)
     (Packet 232, byte-for-byte identical): proves quaternion
     reflection covariance under conjugate `SL2` turns
     (`actualQuaternionReflectTurn`).
   - [ActualPrePointCanonicalPoints432.lean](ActualPrePointCanonicalPoints432.lean)
     (Packet 224),
     [ActualPrePointProfileRead432.lean](ActualPrePointProfileRead432.lean)
     (Packet 228), and
     [ActualPrePointNullQuotient432.lean](ActualPrePointNullQuotient432.lean)
     (Packet 231): proves that the quotient by null vectors has trivial
     null space (`actualQuotientNullZero`) and that separated smeared
     nullness coincides with point-value nullness
     (`actualSeparatedNullIffPointNull`).

| Module | Role | Checked target theorems in `Check.lean` | Declarations in `declarations.tsv` |
| --- | --- | --- | ---: |
| [ActualHardTwoRotatedParent432.lean](ActualHardTwoRotatedParent432.lean) | Target (Cluster 1, Packet 231) | `actualHardPositiveParentFlip`, `actualHardFlipLocalParent_covariant` (2) | 11 |
| [ActualMinPhysicalComparisonColumns432.lean](ActualMinPhysicalComparisonColumns432.lean) | Target (Cluster 1, Packet 231) | `actualMinOrderedInverseCommutes`, `actualCurrentComparisonU_intertwines` (2) | 18 |
| [ActualMinPhysicalSignedPlacementAverage432.lean](ActualMinPhysicalSignedPlacementAverage432.lean) | Target (Cluster 1, Packet 231) | `actualPhysicalOrientationAverage_intertwines`, `actualPhysicalNormalizedIntertwine` (2) | 3 |
| [ActualPhysicalHalfWordPhase432.lean](ActualPhysicalHalfWordPhase432.lean) | Target (Cluster 2, Packet 202) | `physical_native_phase`, `physical_phase_survives` (2) | 8 |
| [ActualPhysicalUpperRead432.lean](ActualPhysicalUpperRead432.lean) | Target (Cluster 2, Packet 221) | `native_physical_pair_word`, `native_physical_pair_polynomial` (2) | 8 |
| [ActualPrePointDirection432.lean](ActualPrePointDirection432.lean) | Target (Cluster 3, Packet 206) | `actualDistinctTimeSpinFrame` (1) | 10 |
| [ActualPrePointQuaternionReflection432.lean](ActualPrePointQuaternionReflection432.lean) | Target (Cluster 3, Packet 232) | `actualQuaternionReflectTurn` (1) | 2 |
| [ActualPrePointNullQuotient432.lean](ActualPrePointNullQuotient432.lean) | Target (Cluster 3, Packet 231) | `actualQuotientNullZero`, `actualSeparatedNullIffPointNull` (2) | 16 |
| [ActualHardTwoSignedFiberFlip432.lean](ActualHardTwoSignedFiberFlip432.lean) | QuickPack dep (Cluster 1, Packet 231) | imported by `ActualHardTwoRotatedParent432` | 6 |
| [NativeCAR432.lean](NativeCAR432.lean) | QuickPack dep (Cluster 2) | imported by `ActualHeatHalfWord432`, `NativeHalfWordBinding432` | 81 |
| [ActualHeatHalfWord432.lean](ActualHeatHalfWord432.lean) | QuickPack dep (Cluster 2) | imported by `ActualPhysicalHalfWordPhase432`, `ActualPhysicalUpperRead432` | 17 |
| [NativeHalfWordBinding432.lean](NativeHalfWordBinding432.lean) | QuickPack dep (Cluster 2) | imported by `ActualPhysicalUpperRead432` | 13 |
| [ActualPrePointCanonicalPoints432.lean](ActualPrePointCanonicalPoints432.lean) | Support dep (Cluster 3, Packet 224) | imported by `ActualPrePointProfileRead432`, `ActualPrePointNullQuotient432` | 4 |
| [ActualPrePointProfileRead432.lean](ActualPrePointProfileRead432.lean) | Support dep (Cluster 3, Packet 228) | imported by `ActualPrePointNullQuotient432` | 6 |

See the [external client](Check.lean) for the exact **14** checked
headline theorem signatures across all 8 top modules (zero weakening),
[declarations.tsv](declarations.tsv) for all **203** exported
declarations checked for axioms, and [DIFF_SUMMARY.md](DIFF_SUMMARY.md)
for the exact unified diffs against `origin/main` (6/14 local modules
compile byte-for-byte verbatim; 8/14 required only minimal Lean 4.32
syntax/tactic/linter fixes with zero statement changes).

### Scope and limitations

This package proves **conditional** finite algebraic, geometric,
half-word phase, and pre-point quotient results, promoting the 14
Packet 202/206/221/224/228/231/232 modules from uncompiled drafts to
fully kernel-replayed Lean 4.32 modules. It makes **no claim** of an
unconditional construction, completion of
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639),
mass gap, score change, or acceptance ledger update. In particular:

- All results are conditional on the explicit invertibility,
  intertwining, representation, smearing-read (`hread`), and
  point-value (`hpoint`) hypotheses supplied to each theorem.
- Downstream continuum reconstruction, Osterwalder-Schrader positivity
  assembly, and mass-gap estimates remain outside this package.

## Reproduce

Of the 181 reachable `research/` modules pinned in
[upstream.tsv](upstream.tsv):

- **166 modules** (`124` top-level + `42` `XuGap.*`) are already
  byte-identical on `main` under
  `n1/research/target_many_fields_20261231/research/` (merged in
  [#2453](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2453)).
- **15 modules** (`TargetReconstruction.Statements` and 14
  `TargetReconstruction.Statements.*` modules) are shipped directly
  under [research/](research/) at the exact paths pinned in
  [upstream.tsv](upstream.tsv).

The 93 `project/` modules (`30` `Paper.*` and `63` `YM.*`, with **no
`Paper.TargetTests`**) are assembled from the frozen adjoint overlap
project in
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
(`42f7a7c53f36b457914ee117de7a1a465633b998`, upstream chiral repo
`986dd35e0c0c930b90b0cd5886fb066ff7126be0`).

From the repository root with commit
`42f7a7c53f36b457914ee117de7a1a465633b998` fetched, use Bash and a fresh
scratch directory. Set `MATH` to a Mathlib checkout at
`81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256
`015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`) with
its binary cache (`lake exe cache get`). Set `LEAN` to the absolute path
to Lean 4.32.0 (`8c9756b28d64`) with `leanchecker` alongside it.

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_packet231_20261231"
base_research="$PWD/n1/research/target_many_fields_20261231/research"
scratch="$(mktemp -d)"
mkdir -p "$scratch/research"
cp -R "$base_research/." "$scratch/research/"
cp -R "$pkg/research/." "$scratch/research/"
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research "$scratch/research"
python3 -IB -W error "$pkg/verify.py" --project project --research "$scratch/research" \
  --mathlib "$MATH" --lean "$LEAN" --jobs 160 --out exact175
```

For full transitive `--fresh` kernel replay in a single run, pass
`--out proof175 --fresh`.

### Verified receipts

[verify.py](verify.py) hashes the [local inventory](SHA256SUMS)
(`MANIFEST` SHA256
`2b161b9a1fc2188d9d0d5bbd160447e8920e772827f7b4ab7410edb4ae03529a`) and
[274 upstream inputs](upstream.tsv) (`181` reachable `research/`
modules: `124` top-level + `42` `XuGap.*` from `#2453` + `15`
`TargetReconstruction.Statements*` shipped here; and `93` assembled
`project/` modules: `30` `Paper.*` + `63` `YM.*`; **no
`Paper.TargetTests`** in the closure), checks the exact **289-module**
self-contained from-source root closure of `Check`, and compiles every
module in a fresh output directory with `LEAN_ABORT_ON_PANIC=1`,
`lean -j1 --trust=0`, `-DautoImplicit=false` on `Paper.*`/`YM.*`, and
`-DwarningAsError=true` on all 15 local modules (the 14 library modules
and `Check`).

- **Inventory**: **289-module** self-contained from-source closure
  (`15` local strict `-DwarningAsError=true` = `14` library + `Check` +
  `181` reachable `research/` + `93` `project/` `Paper.*`/`YM.*`; **no
  `Paper.TargetTests`**), **14 client `example` type checks** in
  [Check.lean](Check.lean), **203/203 axiom queries** in
  [declarations.tsv](declarations.tsv) strictly within
  `{propext, Classical.choice, Quot.sound}`, and
  `LEAN_ABORT_ON_PANIC=1` on every single module.
- **Stock build (`exact175`)**: passed in `7:18.31` wall clock
  (`--jobs 160`, exit 0, local replay PASS, zero panics/errors/sorries;
  `exact175/SHA256SUMS` SHA256
  `98f7827c462acf0ba7cf56eae600a3f29af2d59c97f1a03fe3dd1c2b0e8bbb7a`).
- **Standalone `--fresh` kernel replay (`kernel-exact175`)**:
  `leanchecker -v --fresh Check` with `LEAN_ABORT_ON_PANIC=1` passed in
  `20:34.55` wall clock (exit 0, `replaying Check with --fresh`, zero
  `PANIC`/`error:`/`sorry`; `RECEIPT` SHA256
  `ae6d686c5f3810ebe85396b4cd1e4c07320135ef9656ec67db915e5aaa359fec`,
  `Check.olean` SHA256
  `a3cb0b18c6d59cc4c9dc4f077b9a4b3ad56797b3e31593f3db0965105b55e3b2`).
- **Full from-source build + `--fresh` kernel replay (`proof175 --fresh`)**:
  rebuilt all 289 modules from source with `LEAN_ABORT_ON_PANIC=1` and
  ran `leanchecker -v --fresh Check` in `27:08.19` wall clock
  (`--jobs 160`, exit 0, zero panics/errors/sorries).
- **Object equivalence**: all **15/15** local `.olean` objects (and
  all **289/289** closure `.olean` objects) matched byte-for-byte
  between `exact175` and `proof175`:
  - `ActualHardTwoRotatedParent432.olean` `dc148645a963f92b8841ad3e37bd2e316e4e27b1968d55832a9adf6402631ffa`
  - `ActualHardTwoSignedFiberFlip432.olean` `e1d6c805d3e260df88eb5abb486c734e33518212910a6b6235a715a5c38ba059`
  - `ActualHeatHalfWord432.olean` `a1f22a918c233e2b2b169b0f7cbd8612b2874168d15067ba351dc755bffbf8d1`
  - `ActualMinPhysicalComparisonColumns432.olean` `aa6940c73e9f66a413c96918debfe2840eac774dc531631e80c8bebb8101c52f`
  - `ActualMinPhysicalSignedPlacementAverage432.olean` `5a2113da31aa68e1fdbaa4f125cc180152f856fda15aa492f6595f08ee556bea`
  - `ActualPhysicalHalfWordPhase432.olean` `6d5efb9d2d9a2170f432cc4e9854b9e68e828dadf8eef9cd02768a8a626df7dd`
  - `ActualPhysicalUpperRead432.olean` `a9a992efba60bd01d6d1ece086ced4bd19d16b732a14a8e06752909645922dd3`
  - `ActualPrePointCanonicalPoints432.olean` `dc7a9449da9d95d8a8d51340794ef3f176aa12da9ba79fcff7a5c4413f34cc9b`
  - `ActualPrePointDirection432.olean` `a65b87a8ade08780f07c9d051536d2cc29eea3037ac0e159b876b76ff1b36f94`
  - `ActualPrePointNullQuotient432.olean` `e516a64dde169a3f91f70e97251db4447a731563039fd36bd97f6f6b3e2da0d9`
  - `ActualPrePointProfileRead432.olean` `a8f65a89546342f0a6b6a353d460ea848cd0a9ad97c851ec0127d812bae0cd1b`
  - `ActualPrePointQuaternionReflection432.olean` `a6917e5d5690163d24043b636fea79439d76a7413b25fb1205bbb3ced2280d3d`
  - `Check.olean` `a3cb0b18c6d59cc4c9dc4f077b9a4b3ad56797b3e31593f3db0965105b55e3b2`
  - `NativeCAR432.olean` `f97fad36b046de2a759ad60d44784c4ad82e9e67b3228cf806fe9833dfa034ed`
  - `NativeHalfWordBinding432.olean` `490d714979524bec046ab487808e2f0b639f38a777ed00a35a657ee92cd01c43`
