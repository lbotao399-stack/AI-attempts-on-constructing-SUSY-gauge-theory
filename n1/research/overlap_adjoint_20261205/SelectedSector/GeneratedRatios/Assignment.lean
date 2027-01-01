import RatioWords.Actual

/-! Measurability of the resolved Wick assignments via the fixed ordered output word. No topology on the full exterior algebra is required. -/
namespace XuGap.GeneratedRatios
noncomputable section
open scoped BigOperators

open ActualWickOrderedRecords851 ActualWickRecordDecoration851 ActualOrderedPathProduct851
open ActualGeneratedPathRow851 ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
open ActualExteriorCoefficientRead851 ActualWickGeneratedBase851 ActualGeneratedComponentIntegrated851
open MeasureTheory
variable {Z Out : Type} [MeasurableSpace Z] [LinearOrder Out] {n : ℕ}
  {O : Fin n → Type} {P : (i : Fin n) → Fin n → Type}
  (a : Z → ∀ i, O i → ℂ) (c : Z → ∀ i j, P i j → ℂ)
  (target : ∀ i, O i → Out) (h : ℝ) (out : Finset Out)
  (ha : ∀ i p, Measurable fun z => a z i p) (hc : ∀ i j p, Measurable fun z => c z i j p)

include ha hc in
theorem assigned (i : Fin n) (d : SlotChoice (O:=O) (P:=P) i) :
    Measurable (fun z => actualAssignedCoeff (a z) (c z) h i d) := by
  rcases d with p | p | q
  · exact ha i p
  · exact (hc i p.1 p.2).div_const _
  exact measurable_const

include ha hc in
theorem record (t : WickRecord (Fin n)) (d : ∀ i, SlotChoice (O:=O) (P:=P) i) :
    Measurable (fun z => actualRecordPathRead (a z) (c z) target h out t d) := by
  classical
  by_cases e : generatedMatch t d
  · unfold generatedMatch at e
    simp only [actualRecordPathRead,markedSlotValue,e,if_true,actualOrderedProductFinRange,
      actualAssignedKernelProduct,smul_smul,map_smul,smul_eq_mul]
    apply Measurable.mul _ measurable_const
    apply Measurable.mul measurable_const
    simp_rw [← List.prod_toFinset _ (List.nodup_finRange n)]
    exact Finset.measurable_prod _ (fun i _ => assigned a c h ha hc i (d i))
  simp only [actualRecordPathMismatchZero _ _ _ _ _ _ _ e]
  exact measurable_const

end
end XuGap.GeneratedRatios
#print axioms XuGap.GeneratedRatios.assigned
#print axioms XuGap.GeneratedRatios.record
