import Step05ActualFirstOptionalExponentMayerDelta432
import OriginalActualChosenSeedSector851
import ActualFirstOptionalVariantRootSelection432

/-! Actual first fine/noise default values on literal physical Input.
The original chosen alternative is guarded by its full structural
eligibility and its complete hard-argument protector OUTSIDE the
value-minus-one; absent variants are not evaluated. The selected
original physical key subtype and H300 mandatory predicate remain
the inputs of the existing actual sector ledger. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
open XuGap.ActualChosenSeedSector851
variable {F B C K:Type*}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C] {n m:ℕ}[NeZero n][NeZero m]
variable {Z:Type*}

abbrev ActualFirstRawDefaultKey432 (F B:Type*) := F⊕B

def actualFirstRawDefaultValue432
    (X:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (χ:ℝ→ℝ)(δ W:ℝ):ActualFirstRawDefaultKey432 F B→ℝ
  | .inl p=>smallProfile χ (δ*X.t) (chord (X.fineGroup p))
  | .inr b=>smallProfile χ (W*X.t) (chord (X.noiseGroup b))

def actualFirstRawDefaultOptional432
    (X:Z→Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (χ:ℝ→ℝ)(δ W:ℝ)
    (eligible required:ActualFirstRawDefaultKey432 F B→Bool)
    (protector:Z→ActualFirstRawDefaultKey432 F B→ℂ)
    (z:Z)(k:ActualFirstRawDefaultKey432 F B):ℂ:=
  if eligible k && !required k then actualFirstOptionalDefault432
    (actualFirstRawDefaultValue432 (X z) χ δ W k:ℂ) (protector z k) else 0

theorem actualFirstRawDefaultOptional_zeroRequired432
    (X:Z→Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (χ:ℝ→ℝ)(δ W:ℝ)(eligible required:ActualFirstRawDefaultKey432 F B→Bool)
    (protector:Z→ActualFirstRawDefaultKey432 F B→ℂ)
    (z:Z)(k:ActualFirstRawDefaultKey432 F B)(h:required k=true):
    actualFirstRawDefaultOptional432 X χ δ W eligible required protector z k=0:=by
  simp [actualFirstRawDefaultOptional432,h]

/-- Literal protected default delta on the same selected physical
key: same true protector or its separate actual measured difference.
No additional factor is placed in the mandatory owner product. -/
theorem actualFirstRawDefaultOptionalDelta432
    (X:Z→Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (χ:ℝ→ℝ)(δ W:ℝ)(eligible required:ActualFirstRawDefaultKey432 F B→Bool)
    (protector:Z→ActualFirstRawDefaultKey432 F B→ℂ)
    (z w:Z)(k:ActualFirstRawDefaultKey432 F B)
    (he:eligible k=true)(hr:required k=false):
    ‖actualFirstRawDefaultOptional432 X χ δ W eligible required protector z k-
      actualFirstRawDefaultOptional432 X χ δ W eligible required protector w k‖≤
    ‖(actualFirstRawDefaultValue432 (X z) χ δ W k:ℂ)-
      (actualFirstRawDefaultValue432 (X w) χ δ W k:ℂ)‖*‖protector z k‖+
      ‖(actualFirstRawDefaultValue432 (X w) χ δ W k:ℂ)-1‖*
        ‖protector z k-protector w k‖:=by
  simp only [actualFirstRawDefaultOptional432,he,hr,Bool.not_false,
    Bool.true_and,if_true,actualFirstOptionalDefault432]
  let A:ℂ:=actualFirstRawDefaultValue432 (X z) χ δ W k
  let B:ℂ:=actualFirstRawDefaultValue432 (X w) χ δ W k
  have heq:(A-1)*protector z k-(B-1)*protector w k=
      (A-B)*protector z k+(B-1)*(protector z k-protector w k):=by ring
  change ‖(A-1)*protector z k-(B-1)*protector w k‖≤_
  rw [heq]
  simpa only [norm_mul] using norm_add_le ((A-B)*protector z k)
    ((B-1)*(protector z k-protector w k))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawDefaultOptionalDelta432
