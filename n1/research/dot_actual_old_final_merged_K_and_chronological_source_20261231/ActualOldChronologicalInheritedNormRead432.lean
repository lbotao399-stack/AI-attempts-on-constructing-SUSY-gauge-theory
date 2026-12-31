import ActualOldChronologicalInheritedPreSum432

/-! Actual later-stage inherited bank positive aggregate
and selected subset read stability. This is on one fixed
held chart, with actual original old marked occurrence
banks. It uses physical all-output exterior l1 and the
original external disjoint/Koszul product. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo
open XuGap.ActualWickOrderedRecords851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]

theorem actualOldChronologicalInheritedUnitNorm432(r:ℝ):
    actualEvaluatedMarkBankNorm r
      (fun I:Finset Mark=>if I=∅ then (1:OldInheritedExt432 N.val) else 0)=1:=by
  classical
  have he:actualOutputBasis (O:=SignedSlot (Slot N.val)) ∅=(1:OldInheritedExt432 N.val):=by
    simpa [openProduct] using actualSortedOpenBasis (O:=SignedSlot (Slot N.val)) [] (by simp)
  have h1:actualExteriorL1 (1:OldInheritedExt432 N.val)=1:=by
    rw [←he]
    simp [actualExteriorL1,actualOutputCoefficient]
  unfold actualEvaluatedMarkBankNorm
  rw [Finset.sum_eq_single ∅]
  · simp [h1]
  · intro I _ hI;simp [hI,actualExteriorL1_zero']
  · simp

theorem actualOldChronologicalInheritedNormBound432(odd:Mark→Bool)(r:ℝ)(hr:0≤r)
    (w:List (Finset Mark→OldInheritedExt432 N.val)):
    actualEvaluatedMarkBankNorm r (actualOldChronologicalInheritedProduct432 odd w)≤
      (w.map (actualEvaluatedMarkBankNorm r)).prod:=by
  classical
  induction w with
  | nil=>simp [actualOldChronologicalInheritedProduct432,actualOldChronologicalInheritedUnitNorm432]
  | cons F rest ih=>
    simp only [actualOldChronologicalInheritedProduct432,List.map_cons,List.prod_cons]
    exact (actualEvaluatedMarkBankMul odd r hr F _).trans
      (mul_le_mul_of_nonneg_left ih (by unfold actualEvaluatedMarkBankNorm; positivity))

/-- Exact per-chosen subset record, not equality of an
already integrated/external summed history. The supplied
old coefficients agree at the chosen subset for each actual
occurrence as obtained from its genuine prior read record.
This permits arbitrary values at all unchosen subsets. -/
theorem actualOldChronologicalInheritedChosenReadEq432(odd:Mark→Bool)
    (w w':List (Finset Mark→OldInheritedExt432 N.val))
    (choices:List (Finset Mark×Finset Mark))(S:Finset Mark)
    (hlen:w.length=w'.length)
    (hchoice:choices.length=w.length)
    (h:∀i:Fin w.length,
      (w.get i) (choices.get ⟨i.val,hchoice.symm ▸ i.isLt⟩).1=
      (w'.get ⟨i.val,hlen ▸ i.isLt⟩) (choices.get ⟨i.val,hchoice.symm ▸ i.isLt⟩).1):
    actualOldChronologicalInheritedChoice432 odd w S choices=
      actualOldChronologicalInheritedChoice432 odd w' S choices:=by
  induction w generalizing w' choices S with
  | nil=>
    have hw:w'=[]:=List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    have hc:choices=[]:=List.length_eq_zero_iff.mp (by simpa using hchoice)
    simp [hw,hc,actualOldChronologicalInheritedChoice432]
  | cons F rest ih=>
    cases w' with
    | nil=>simp at hlen
    | cons F' rest'=>
      cases choices with
      | nil=>simp at hchoice
      | cons q qs=>
        have h0:F q.1=F' q.1:=by simpa using h ⟨0,by simp⟩
        have hl:rest.length=rest'.length:=by simpa using hlen
        have hc:qs.length=rest.length:=by simpa using hchoice
        have ht:∀i:Fin rest.length,
            (rest.get i) (qs.get ⟨i.val,hc.symm ▸ i.isLt⟩).1=
            (rest'.get ⟨i.val,hl ▸ i.isLt⟩) (qs.get ⟨i.val,hc.symm ▸ i.isLt⟩).1:=by
          intro i
          simpa using h i.succ
        simp only [actualOldChronologicalInheritedChoice432,h0]
        rw [ih rest' qs q.2 hl hc ht]

end
end Step17Source.Occupied.Marked
