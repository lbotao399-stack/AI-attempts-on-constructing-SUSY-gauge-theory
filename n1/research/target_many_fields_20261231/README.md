# Actual finite selected-gas component factorization, occupied incoming copies, and literal occurrence roster

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang (guoshaoyang-pku) is the human operator. This Lean 4.32
package promotes Packet 218
([#2350](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2350),
`539343189dfd70a4da65692d9df551e35cbb940b`)
`ActualOccupiedComponentLiteralOccurrenceRoster432` together with its
Packet 203 (`2f458155035e271da9d2e157218450363b940bf5`) top modules
(`ActualLemma11SameLawComponentFactor432`,
`ActualOccupiedIncomingRegularCopies432`) and their 225 reachable
transitive `research/` dependencies from uncompiled drafts into a
self-contained, fully kernel-replayed Lean 4.32 closure over the frozen
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
project modules (`Paper.*`/`YM.*`). Verified and packaged with Gemini on
`pro5kvrdma5`/`pro5kvrdma4`.

## Result

This package promotes the 3-module ManyFields171 top cluster together
with its exact 225-module reachable ported `research/` dependency
closure from source-only drafts into a fully verified and
`leanchecker --fresh` replayed **322-module** Lean 4.32.0 closure
(`4` local strict modules including `Check.lean` + `225` reachable
ported `research/` modules + `93` assembled `project/` modules; `17`
unreachable modules from the 245-file staging tree pruned; **no
`Paper.TargetTests`** in the closure):

1. **Selected physical component factorization (`ActualLemma11SameLawComponentFactor432`)**
   ([ActualLemma11SameLawComponentFactor432.lean](ActualLemma11SameLawComponentFactor432.lean)):
   identifies the exact physical component of every selected gas vertex
   (`actualVertexMemberComponent`), proves exact product factorization
   of the full selected factor roster over physical components on the
   literal used Gaussian and reference fibers
   (`actualSelectedFactorProductExact`), and verifies fiber completion
   on live reference coordinates (`actualCompleteReferenceFiber_live`).
2. **Occupied incoming regular copies (`ActualOccupiedIncomingRegularCopies432`)**
   ([ActualOccupiedIncomingRegularCopies432.lean](ActualOccupiedIncomingRegularCopies432.lean)):
   models repeated incoming regular exponential copies in the occupied
   selected bank (`actualOccupiedSelectedBank`), proves that all copies
   of a label sharing a projected anchor belong to a single physical
   component (`actualIncomingCopiesOneComponent`), proves the
   all-or-zero component copy count (`actualIncomingCountAllOrZero`) and
   single global factorial identity (`actualIncomingFactorialOnce`), and
   recovers the repeated-copy numerator product
   (`actualIncomingCopyNumerator`).
3. **Literal old-occurrence roster for occupied components (`ActualOccupiedComponentLiteralOccurrenceRoster432`)**
   ([ActualOccupiedComponentLiteralOccurrenceRoster432.lean](ActualOccupiedComponentLiteralOccurrenceRoster432.lean)):
   enumerates every member of an actual finite occupied component
   bijectively (`actualOldComponentKey_mem`,
   `actualOldComponentKey_injective`, `actualOldComponentKey_complete`),
   assigns injective global occurrence numbers and nodup component ID
   rosters (`actualOldOccurrenceNumber_injective`,
   `actualOldOccurrenceIDs_length`, `actualOldOccurrenceIDs_nodup`,
   `actualOldOccurrenceReads_sub`), partitions exponential copies by
   source label with exact factorial inverse products
   (`actualOldExponentialPositions_disjoint`,
   `actualOldExponentialCard`, `actualFirstExponentGroup_card`,
   `actualFirstExponentialGroups_disjoint`,
   `actualFirstExponentialGroups_factorial`), and builds the
   nonempty pairwise-disjoint marked occurrence input list
   (`actualOldMarkedInput_length`, `actualOldMarkedInput_nonempty`,
   `actualOldMarkedInput_pairwise`).

| Module | Checked target theorems | Role |
| --- | --- | --- |
| [ActualLemma11SameLawComponentFactor432.lean](ActualLemma11SameLawComponentFactor432.lean) | `actualVertexMemberComponent`, `actualSelectedFactorProductExact`, `actualCompleteReferenceFiber_live` (3 checks) | Exact selected physical factor product over components on literal used Gaussian/reference fibers |
| [ActualOccupiedIncomingRegularCopies432.lean](ActualOccupiedIncomingRegularCopies432.lean) | `actualIncomingCopiesOneComponent`, `actualIncomingCountAllOrZero`, `actualIncomingFactorialOnce`, `actualIncomingCopyNumerator` (4 checks) | Occupied incoming regular copy bank, single-component anchor grouping, and one-time factorial identity |
| [ActualOccupiedComponentLiteralOccurrenceRoster432.lean](ActualOccupiedComponentLiteralOccurrenceRoster432.lean) | `actualOldComponentKey_{mem,injective,complete}`, `actualOldOccurrenceNumber_injective`, `actualOldOccurrenceIDs_{length,nodup}`, `actualOldOccurrenceReads_sub`, `actualOldExponentialPositions_disjoint`, `actualOldExponentialCard`, `actualFirstExponentGroup_card`, `actualFirstExponentialGroups_{disjoint,factorial}`, `actualOldMarkedInput_{length,nonempty,pairwise}` (15 checks) | Exhaustive numbered old-occurrence roster, exponential copy groups, and marked occurrence input for occupied components |

See the [external client](Check.lean) for the exact **22** checked
theorem signatures across the 3 top modules,
[declarations.tsv](declarations.tsv) for all **60** exported
declarations checked for axioms, and
[DIFFS_VS_ORIGIN_MAIN.patch](DIFFS_VS_ORIGIN_MAIN.patch) for the
complete Lean 4.32 adaptation diff against `origin/main`.

### Minimal Lean 4.32 compatibility fixes and upstream audit note

- **34/245 minimal Lean 4.32 compatibility fixes**: across the 245-file
  staged `research` tree drawn from `origin/main` (Packet 218, Packet
  203, and their earlier native referee source packets), **34 files**
  required minimal Lean 4.32.0 compatibility fixes (recorded in full in
  [DIFFS_VS_ORIGIN_MAIN.patch](DIFFS_VS_ORIGIN_MAIN.patch)): 3 top local
  modules, 26 reachable `research/` dependencies, and 5 `XuGap.*` files
  that were subsequently pruned as unreachable from `Check.lean`. The
  other 199 reachable `research/` modules compiled verbatim without
  modification.
- **Unused upstream bug spotted in Packet 187**: while porting
  `OriginalActualOwnerAllFlaggedMagnitude851.lean` (from
  `n1/research/native_referee_source_packet187_20261231`,
  `058907cfada5fa4f93fdba8c127dc080e051b50c`), the theorem
  `actualPositiveOwnerMagnitude` was found to be missing the hypothesis
  `(hcd : 0 ≤ X.cd)` required to justify nonnegativity in the flagged
  magnitude split. The minimal fix `(hcd : 0 ≤ X.cd)` is included in
  [DIFFS_VS_ORIGIN_MAIN.patch](DIFFS_VS_ORIGIN_MAIN.patch) and in
  [research/OriginalActualOwnerAllFlaggedMagnitude851.lean](research/OriginalActualOwnerAllFlaggedMagnitude851.lean).
  This theorem is unused by the 3 top target modules (the module enters
  only through the reachable import graph).

### Scope and limitations

This package proves **conditional** finite combinatorial, factorization,
and occurrence-roster results for the actual selected gas and occupied
component structures, promoting Packet 218
([#2350](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2350))
`ActualOccupiedComponentLiteralOccurrenceRoster432` and its Packet 203
dependencies from uncompiled drafts to fully replayed Lean 4.32 modules.
It makes **no claim** of an unconditional construction, completion of
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639),
mass gap, score change, or acceptance ledger update. In particular:

- All results are conditional on the selected gas bank, projected
  support/anchor bindings (`hW`, `hR`, `hAnchor`), and legality
  hypotheses (`hLegal`) passed into the theorems.
- The CAR word ordering, grouped repair-instruction marginal, occupied
  coefficient registration, analytic cluster bounds, and continuum
  construction remain outside this package.

## Reproduce

The 225 reachable ported `research/` dependencies are shipped directly
under [research/](research/) matching the exact paths in
[upstream.tsv](upstream.tsv). The 93 `project/` modules (`30` `Paper.*`
and `63` `YM.*`, with **no `Paper.TargetTests`**) are assembled from the
frozen adjoint overlap project in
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
pkg="$PWD/n1/research/target_many_fields_20261231"
scratch="$(mktemp -d)"
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research "$pkg/research"
python3 -IB -W error "$pkg/verify.py" --project project --research "$pkg/research" \
  --mathlib "$MATH" --lean "$LEAN" --jobs 160 --out exact171
```

For full transitive `--fresh` kernel replay in a single run, pass
`--out proof171 --fresh`.

### Verified receipts

[verify.py](verify.py) hashes the [local inventory](SHA256SUMS)
(`MANIFEST` SHA256
`ed3de8acf8a8c743f87cee7e2154c08f89d01883a514c63422998f5b16242546`) and
[318 upstream inputs](upstream.tsv) (`225` reachable ported `research/`
modules: `178` top-level + `47` `XuGap.*`; and `93` assembled `project/`
modules: `30` `Paper.*` + `63` `YM.*`; **no `Paper.TargetTests`** in the
closure; `17` unreachable staging modules pruned), checks the exact
**322-module** self-contained from-source root closure of `Check`, and
compiles every module in a fresh output directory with
`LEAN_ABORT_ON_PANIC=1`, `lean -j1 --trust=0`, `-DautoImplicit=false` on
`Paper.*`/`YM.*`, and `-DwarningAsError=true` on all 4 local modules
(`ActualLemma11SameLawComponentFactor432`,
`ActualOccupiedIncomingRegularCopies432`,
`ActualOccupiedComponentLiteralOccurrenceRoster432`, and `Check`).

- **Inventory**: **322-module** self-contained from-source closure
  (`4` local strict `-DwarningAsError=true` + `225` reachable ported
  `research/` + `93` `project/` `Paper.*`/`YM.*`; `17` unreachable
  pruned; no `Paper.TargetTests`), **22 client `example` type checks**
  in [Check.lean](Check.lean), **60/60 axiom queries** in
  [declarations.tsv](declarations.tsv) strictly within
  `{propext, Classical.choice, Quot.sound}`, and `LEAN_ABORT_ON_PANIC=1`
  on every single module.
- **Stock build (`exact171`)**: passed in `7:54.95` wall clock
  (`--jobs 160`, exit 0, local replay PASS, zero panics/errors/sorries).
- **Standalone `--fresh` kernel replay (`kernel-exact171`)**:
  `leanchecker -v --fresh Check` with `LEAN_ABORT_ON_PANIC=1` passed in
  `20:29.66` wall clock (exit 0, `replaying Check with --fresh`, zero
  `PANIC`/`error:`/`sorry`; `RECEIPT` SHA256
  `c0e5cde58d7e7bdc284624d68c7734e37c46dac07b0a243adcc45e3bd8afc0a1`,
  `Check.olean` SHA256
  `a94dddc79b571f678c9f3d426f7582ec9f001e209747e76eabbf15e97a700550`,
  `exact171/SHA256SUMS` SHA256
  `7ad418ec21a147b0c5221e3a1876e9c4caf2b4700f961799825003c893aa036a`).
- **Full from-source build + `--fresh` kernel replay (`proof171 --fresh`)**:
  rebuilt all 322 modules from source with `LEAN_ABORT_ON_PANIC=1` and
  ran `leanchecker -v --fresh Check` in `28:03.11` wall clock
  (`--jobs 160`, exit 0, zero panics/errors/sorries).
- **Object equivalence**: all **322/322** closure `.olean` objects
  (including all **4/4** local `.olean` objects:
  `ActualLemma11SameLawComponentFactor432.olean`
  `2b4fca5bc5cf3face8f2f31f2bb13ec8e293238a4597c7cd84a5a6b255d3d0ea`,
  `ActualOccupiedComponentLiteralOccurrenceRoster432.olean`
  `7a3168c06eed1b36ddac60edd380d715d9215671a54de14351e7101f96189cc4`,
  `ActualOccupiedIncomingRegularCopies432.olean`
  `67d17cb1ee5ca9ed34286a76b3eacac83fe1b275b816602b71981ba01f99f498`, and
  `Check.olean`
  `a94dddc79b571f678c9f3d426f7582ec9f001e209747e76eabbf15e97a700550`)
  matched byte-for-byte between `exact171` and `proof171`.
