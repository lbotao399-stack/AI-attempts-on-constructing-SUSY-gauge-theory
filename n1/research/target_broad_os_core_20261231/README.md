# Broad OS core, chain-energy bounds, and past-word embedding from periodic smeared correlations

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang (guoshaoyang-pku) is the human operator. This Lean 4.32
package stacks on [#2323](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2323)
(`74e1b05831534453cc38c6ec24a9853fe744a163`, `origin/work/word-inputs-20261231`),
promotes Packet 218 ([#2350](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2350),
`origin/main` `7a0a30a1f3dd9661c341e3a195483f8dc2321d22`) Tier 1 drafts
plus `ActualPrePointPastEmbedding432` to fully kernel-replayed Lean 4.32
modules, and was verified and packaged with Gemini on
`pro5kvrdma5`/`pro5kvrdma4`.

## Result

This package promotes the 10 Tier-1 `ActualHalfDisjoined*432` broad-OS-core
and chain-energy drafts from Packet 218 ([#2350](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2350))
together with `ActualPrePointPastEmbedding432` (retargeted from the
superseded `ActualPrePointOSCore432` import to
`TargetBroadOSCore.ActualHalfDisjoinedOSCore432`) from uncompiled drafts
into a self-contained, fully replayed 11-module Lean 4.32 cluster
(`TargetBroadOSCore.*`), preserving all mathematical statements faithfully
(see [DIFF_SUMMARY.md](DIFF_SUMMARY.md) for the exact per-file Lean 4.32
diffs against `7a0a30a1f`):

1. **Broad half-disjoined OS core and algebraic carrier**
   ([ActualHalfDisjoinedOSCore432.lean](TargetBroadOSCore/ActualHalfDisjoinedOSCore432.lean),
   [ActualHalfDisjoinedAlgebraicCarrier432.lean](TargetBroadOSCore/ActualHalfDisjoinedAlgebraicCarrier432.lean)):
   constructs the Hilbert-space completion (`actualSelectedHalfDisjoinedCompletion`),
   normalized vacuum vector and continuous vacuum functional
   (`actualHalfDisjoinedVacuumRead`), and algebraic range carrier with finite
   half-disjoined linear representations (`actualHalfReadRangeCarrier`,
   `actualFiniteHalfDisjoinedRepresentation`) on `HalfDisjoinedWord` via the
   self-contained donor `XuGap.OriginalU05OSCompletion851`.
2. **Periodic reflection, motion binding, and long-pair bounds**
   ([ActualHalfDisjoinedPeriodBinding432.lean](TargetBroadOSCore/ActualHalfDisjoinedPeriodBinding432.lean),
   [ActualHalfDisjoinedMotionBinding432.lean](TargetBroadOSCore/ActualHalfDisjoinedMotionBinding432.lean),
   [ActualHalfDisjoinedLongPairs432.lean](TargetBroadOSCore/ActualHalfDisjoinedLongPairs432.lean)):
   binds the half-disjoined OS completion to limits of periodic smeared
   correlations satisfying `PeriodicLaws` (`actualHalfCompletionFromPeriods`),
   proves slab insertion (`actualHalfAppendSlab`), translation invariance and
   reflected-shift adjointness (`actualMoveInvariant`, `actualHalfMoveAdjoint`),
   and uniform boundedness of shifted broad pairs along `actualEarlierVector`
   (`boundedBroadFromPeriods`).
3. **Broad chain refinement, shift continuity, cell bounds, and chain growth**
   ([ActualHalfDisjoinedChainRefine432.lean](TargetBroadOSCore/ActualHalfDisjoinedChainRefine432.lean),
   [ActualHalfDisjoinedShiftContinuity432.lean](TargetBroadOSCore/ActualHalfDisjoinedShiftContinuity432.lean),
   [ActualHalfDisjoinedSmallCellBound432.lean](TargetBroadOSCore/ActualHalfDisjoinedSmallCellBound432.lean),
   [ActualHalfDisjoinedChainMixed432.lean](TargetBroadOSCore/ActualHalfDisjoinedChainMixed432.lean),
   [ActualHalfDisjoinedChain432.lean](TargetBroadOSCore/ActualHalfDisjoinedChain432.lean)):
   proves outer disjoined refinement (`refine_outer_disjoined`), Schwartz
   shift-difference continuity (`size_shift_sub`), small-support disjoined cell
   bounds (`smallDisjoinedBound`), mixed-scale disjoined chain estimates
   (`mixed_le_disjoined`), and the broad chain-energy node
   (`broadChainNode`) under `Words.SmearedLaws` and `Words.CellBounded`.
4. **Timed past-word isometric embedding**
   ([ActualPrePointPastEmbedding432.lean](TargetBroadOSCore/ActualPrePointPastEmbedding432.lean)):
   embeds the timed `PastWord` Hilbert space isometrically into any broad
   Hilbert-space carrier with matching Gram inner products
   (`actualPastWordEmbedding`) and characterizes surjectivity via dense
   approximation (`actualPastEmbeddingOnto`).

| Module | Headline declarations | Role |
| --- | --- | --- |
| [ActualHalfDisjoinedOSCore432.lean](TargetBroadOSCore/ActualHalfDisjoinedOSCore432.lean) | `actualSelectedHalfDisjoinedCompletion`, `actualHalfDisjoinedVacuumRead` | Broad `HalfDisjoinedWord` OS Hilbert-space completion and vacuum functional |
| [ActualHalfDisjoinedAlgebraicCarrier432.lean](TargetBroadOSCore/ActualHalfDisjoinedAlgebraicCarrier432.lean) | `actualHalfReadRangeCarrier`, `actualFiniteHalfDisjoinedRepresentation` | Range carrier and finite linear representation of half-disjoined vectors |
| [ActualHalfDisjoinedPeriodBinding432.lean](TargetBroadOSCore/ActualHalfDisjoinedPeriodBinding432.lean) | `actualPastHalfDisjoined`, `actualHalfOuterRay`, `actualHalfOuterHermitian`, `actualHalfCompletionFromPeriods` | Reflection positivity, Hermitian symmetry, and OS completion from `PeriodicLaws` |
| [ActualHalfDisjoinedMotionBinding432.lean](TargetBroadOSCore/ActualHalfDisjoinedMotionBinding432.lean) | `actualHalfAppendSlab`, `actualMoveInvariant`, `actualHalfMoveAdjoint` | Past-slab appending, translation invariance, and reflected-move adjointness |
| [ActualHalfDisjoinedChainRefine432.lean](TargetBroadOSCore/ActualHalfDisjoinedChainRefine432.lean) | `refine_outer_disjoined` | Outer-word localization / refinement preserving disjoinedness |
| [ActualHalfDisjoinedLongPairs432.lean](TargetBroadOSCore/ActualHalfDisjoinedLongPairs432.lean) | `bounded_small_disjoined`, `boundedBroadFromPeriods` | Uniform boundedness of time-shifted broad pairs from `PeriodicLaws` |
| [ActualHalfDisjoinedShiftContinuity432.lean](TargetBroadOSCore/ActualHalfDisjoinedShiftContinuity432.lean) | `size_shift_sub` | Quantitative Schwartz seminorm bound for `shift a f - f` |
| [ActualHalfDisjoinedSmallCellBound432.lean](TargetBroadOSCore/ActualHalfDisjoinedSmallCellBound432.lean) | `smallDisjoinedBound` | Small-support disjoined correlation bound from cell bounds |
| [ActualHalfDisjoinedChainMixed432.lean](TargetBroadOSCore/ActualHalfDisjoinedChainMixed432.lean) | `mixed_le_disjoined` | Two-scale mixed cell bound for disjoined outer-plus-chain words |
| [ActualHalfDisjoinedChain432.lean](TargetBroadOSCore/ActualHalfDisjoinedChain432.lean) | `chain_small_disjoined`, `broadChainNode` | Broad chain-energy exponential growth node from `SmearedLaws` and `CellBounded` |
| [ActualPrePointPastEmbedding432.lean](TargetBroadOSCore/ActualPrePointPastEmbedding432.lean) | `actualPastWordEmbedding`, `actualPastEmbeddingOnto` | Linear isometric embedding of timed `PastWord` completion into a broad carrier |

See the [external client](Check.lean) for the exact 15 checked theorem
signatures covering all 11 modules, and [DIFF_SUMMARY.md](DIFF_SUMMARY.md)
for the exact Lean 4.32 adaptation record against Packet 218 (`7a0a30a1f`).

### Scope and limitations

This package proves **conditional** structural results on broad
half-disjoined OS completions, periodic motion/boundedness bindings,
chain-energy growth nodes, and past-word embeddings. It makes **no claim**
of an unconditional construction, completion of
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639),
mass gap, score change, or acceptance ledger update. In particular:

- All periodic OS-core, motion-adjoint, and long-pair results are
  conditional on the selected periodic positivity, reflection, translation,
  and limit hypotheses (`PeriodicLaws`, pointwise convergence of `S i w` on
  `Disjoined` words).
- All broad chain-energy and cell-bound results are conditional on the
  selected smeared correlation, splitting-node, and cell-boundedness
  hypotheses (`Words.SmearedLaws`, `SplitNode`, `Words.CellBounded`).
- `ActualPrePointPastEmbedding432` is retargeted from the superseded
  `ActualPrePointOSCore432` draft import to `ActualHalfDisjoinedOSCore432`
  and proves the conditional isometric embedding and surjectivity criterion
  given matching Gram inner products and dense approximation.

## Reproduce

This package stacks on
[#2323](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2323)
(`74e1b05831534453cc38c6ec24a9853fe744a163`, `origin/work/word-inputs-20261231`)
and uses the frozen adjoint overlap project from
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
(`42f7a7c53f36b457914ee117de7a1a465633b998`, upstream chiral repo
`986dd35e0c0c930b90b0cd5886fb066ff7126be0`). All 48 `research/*` upstream
entries in [upstream.tsv](upstream.tsv) match `#2323` byte-for-byte.

From the repository root with those commits fetched, use Bash and a fresh
scratch directory. Set `MATH` to a Mathlib checkout at
`81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256
`015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`) with
its binary cache (`lake exe cache get`). Set `LEAN` to the absolute path
to Lean 4.32.0 (`8c9756b28d64`) with `leanchecker` alongside it.

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_broad_os_core_20261231"
scratch="$(mktemp -d)"
mkdir "$scratch/research"
git archive 74e1b05831534453cc38c6ec24a9853fe744a163 \
  n1/research/target_reconstruction_20261230 |
  tar -xf - -C "$scratch/research"
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research research
python3 -IB -W error "$pkg/verify.py" --project project --research research \
  --mathlib "$MATH" --lean "$LEAN" --jobs 160 --out exact170
```

For full transitive `--fresh` kernel replay in a single run, pass
`--out proof170 --fresh`.

### Verified receipts

[verify.py](verify.py) hashes the [local inventory](SHA256SUMS) (manifest
SHA256 `30cf15f47b128c059cb2fa6abd1b0fbfe265aabb4101ba809dd3f66e1d6b8456`)
and [75 upstream inputs](upstream.tsv) (44 `TargetReconstruction.*`
modules, 3 `SchwartzKernel.*` donor modules, 1 self-contained Lean 4.32
donor `XuGap.OriginalU05OSCompletion851`, and 27 assembled `project/*`
modules: 10 `Paper.*` and 17 `YM.*`; **no `Paper.TargetTests`** in the
closure), checks the exact **87-module** self-contained from-source root
closure of `Check`, and compiles every module in a fresh output directory
with `LEAN_ABORT_ON_PANIC=1`, `lean -j1 --trust=0` (and
`-DwarningAsError=true` on all 12 local modules including `Check`).

- **Inventory**: 12 local modules (11 `TargetBroadOSCore/*.lean` modules
  and `Check.lean`), 15 client `example` type checks,
  [59/59 axiom queries](declarations.tsv) (all 52 exported theorems plus
  the 7 exported definitions/abbreviations; only `propext`,
  `Classical.choice`, and `Quot.sound` permitted), 87-module transitive
  from-source closure (`12 local + 75 upstream`), `LEAN_ABORT_ON_PANIC=1`
  on every module.
- **Stock build (`exact170`)**: passed in `4m44.54s` wall clock
  (`--jobs 160`, exit 0, local replay PASS, zero panics/errors/sorries).
- **Standalone `--fresh` kernel replay (`kernel-exact170`)**:
  `leanchecker -v --fresh Check` with `LEAN_ABORT_ON_PANIC=1` passed in
  `20m32.35s` (exit 0, `replaying Check with --fresh`, zero
  `PANIC`/`error:`/`sorry`; `RECEIPT` SHA256
  `b4a68c9d88ce82e5da4212d7bba6150294d7a2895c8de451c5f557a50b2d5654`,
  `Check.olean` SHA256
  `771c6c98e1a37e452fe6e7d88473cbbedb169fcf689faa56d3d2d3070f9786be`).
- **Full from-source build + `--fresh` kernel replay (`proof170 --fresh`)**:
  rebuilt all 87 modules from source with `LEAN_ABORT_ON_PANIC=1` and
  ran `leanchecker -v --fresh Check` in `24m17.94s` wall clock (exit 0,
  zero panics/errors/sorries).
- **Object equivalence**: all **12/12** local `.olean` objects
  (`TargetBroadOSCore/*.olean` and `Check.olean`, with `Check.olean`
  SHA256 `771c6c98e1a37e452fe6e7d88473cbbedb169fcf689faa56d3d2d3070f9786be`)
  matched byte-for-byte between `exact170` and `proof170`.
