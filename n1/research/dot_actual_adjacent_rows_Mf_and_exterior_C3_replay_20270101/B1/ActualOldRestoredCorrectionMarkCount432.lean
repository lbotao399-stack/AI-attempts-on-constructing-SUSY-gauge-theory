import ActualOldRestoredCorrectionCompressedMultiplicity432

/-! Actual numbered omitted correction mark count after genuine
completed tuple fiber compression. Each original completed tuple
label carries its literal markedInput occurrence count; the
flagged portion remains unchanged and is added once. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
noncomputable section
variable {Site F R R':Type}[DecidableEq Site][Fintype F][Fintype R]
  [Fintype R'][DecidableEq R']
variable (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)(p:R→R')
variable (mark:R→ℕ)(mark':R'→ℕ)(hMark:∀r,mark r=mark'(p r))

theorem actualOldRestoredCorrectionMarkCount432:
    (∑r:R,omittedMultiplicity B C m r*mark r)=
      ∑q:R',actualOldCompressedCorrectionMultiplicity432 B C m p q*mark' q:=by
  classical
  unfold actualOldCompressedCorrectionMultiplicity432
  simp_rw [Finset.sum_mul,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [hMark r]
  simp_rw [ite_mul,zero_mul]
  simp

theorem actualOldRestoredTotalMarkCountGate432(flagCount:ℕ):
    2≤flagCount+(∑r:R,omittedMultiplicity B C m r*mark r) ↔
      2≤flagCount+(∑q:R',actualOldCompressedCorrectionMultiplicity432 B C m p q*mark' q):=by
  rw [actualOldRestoredCorrectionMarkCount432 B C m p mark mark' hMark]

end
end Step17Source.Occupied.Marked
