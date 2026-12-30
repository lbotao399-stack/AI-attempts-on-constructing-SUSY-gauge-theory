# Owner auxiliary bilinear / literal target bridge

**Scope:** finite exact source binding, not completion of Step16/17/18.
See SOURCE_SCOPE.md for mathematical identities, exact owner and review source
pins, and the open occupied-source comparison.

## Checked files
- OwnerExactPair.lean: 22 audits, same gauge-independent explicit nonzero
  auxiliary factor for pair and vacuum, exact original-basis contact/phase map,
  same physical integral and normalized degree-one chiral row, admitted vacuum
  nonvanishing and regular index-selection result.
- BilinearBirthReading.lean: 4 audits, typed bare two-chiral coefficient
  injectivity and bare quarter-turn phase, no claim of multiscale reading.
- OwnerStep11Binding.lean: 1 audit, actual admitted owner's Step11 target
  numerator vanishing, transported to auxiliary bilinear numerator.
- OwnerAudit.lean: 17 imported owner constituent theorem audits.
- final-replay.log: clean exit zero and all 44 audits solely standard
  propext, Classical.choice, Quot.sound. No sorry or new axiom. 

## Reproduction
Use Lean 4.32.0, owner source commit and pinned Mathlib listed in
SOURCE_SCOPE.md, and earlier bilinear module artifacts. Hosted workspace
layout is encoded in replay-bound.sh. The separately compiled narrow
dependency closure is in lib/ (cache links plus local objects), with 121
exact local source/olean hashes in selected-module-receipts.json. Its
import-only copy differences are in import-header-diffs.txt; original
owner files and proof bodies are unchanged. Build scripts:
link-cache.py (local cache overlay), build.sh and build-selected.py
(compile only missing dependencies), receipt.py (source/owner blob and
object hashes; asserts exact owner source body on copied modules).
Run replay-bound.sh from this directory; it prepends lib to LEAN_PATH
inside lake env to ensure the isolated artifacts are resolved. No global
Mathlib build. Source files frozen in SOURCE_SHA256SUMS. The fallback
diagnostic file is not part of the checked production payload.
