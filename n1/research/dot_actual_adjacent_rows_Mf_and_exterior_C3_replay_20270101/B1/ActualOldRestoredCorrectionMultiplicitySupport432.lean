import ActualOldRestoredCorrectionCompressedMultiplicity432
import ActualOldRestoredCorrectionSupportFlagsQuotient432

/-! Any two genuine original multiplicity distributions with identical
compressed total counts yield the same geometric compressed roster.
This is the geometric prerequisite for a finite homogeneous
multinomial within one actual restored owner; it is not a numeric
multinomial by itself. Source-only draft. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
noncomputable section
variable {Site F R R':Type}[DecidableEq Site][Fintype F][Fintype R]
  [Fintype R'][DecidableEq R']
variable (B:F→Finset Site)(C:R→Finset Site)(m n:R→ℕ)
variable (C':R'→Finset Site)(p:R→R')
variable (hC:∀r,C r=C'(p r))
variable (hM:∀q,actualOldCompressedCorrectionMultiplicity432 B C m p q=
  actualOldCompressedCorrectionMultiplicity432 B C n p q)
local notation "Qm"=>actualOldRestoredCompressedCorrectionRoster432 B C m p
local notation "Qn"=>actualOldRestoredCompressedCorrectionRoster432 B C n p

theorem actualOldRestoredCorrectionMultiplicitySupport432:Qm=Qn:=by
  ext q
  rw [←actualOldCompressedCorrectionMultiplicityPos432 B C m p q,
    ←actualOldCompressedCorrectionMultiplicityPos432 B C n p q,hM q]

def actualOldRestoredCorrectionMultiplicityRosterEquiv432:F⊕↥Qm≃F⊕↥Qn:=
  Equiv.sumCongr (Equiv.refl F)
    (Equiv.subtypeEquivRight (fun q=>by rw [actualOldRestoredCorrectionMultiplicitySupport432 B C m n p hM]))

theorem actualOldRestoredCorrectionMultiplicitySupportEq432(o:F⊕↥Qm):
    actualOldRestoredCompressedSupport432 B C m C' p o=
      actualOldRestoredCompressedSupport432 B C n C' p
        (actualOldRestoredCorrectionMultiplicityRosterEquiv432 B C m n p hM o):=by
  cases o <;> rfl

end
end Step17Source.Occupied.Marked
