import ActualChartGeneratedPerBasisEnvelope432

/-! Borel coefficient on the actual fixed ordered path assignment.
A match is a purely structural predicate. The actual numerical
open/pair values, with the literal h^-2 and accept1, appear only
in the finite product. No exterior-algebra topology is needed. -/
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickRecordDecoration851 ActualWickUniqueness851
  ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
  ActualOrderedPathProduct851 ActualExteriorCoefficientRead851
  ActualGeneratedPathRow851 ActualCanonicalOpenWord851 XuGap.MagneticGrid
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]
variable {Z:Type}[MeasurableSpace Z]

theorem actualGeneratedPayload_measurable432
    (a:Z→∀i,O i→ℂ)(c:Z→∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)
    (ha:∀i p,Measurable (fun z=>a z i p))
    (hc:∀i j p,Measurable (fun z=>c z i j p))
    (d:∀i,SlotChoice (O:=O) (P:=P) i)(out:Finset Out):
    Measurable (fun z=>generatedActualPayload (a z) (c z) target h out d):=by
  classical
  unfold generatedActualPayload
  apply Finset.measurable_sum
  intro t ht
  by_cases hm:generatedMatch t d
  · have hEq:(fun z=>actualRecordPathRead (a z) (c z) target h out t d)=
        (fun z=>t.sign*(∏i,actualAssignedCoeff (a z) (c z) h i (d i))*
          actualOutputCoefficient out (openProduct (signedBasis Out)
            (actualAssignedOpenWord432 target d))) := by
      funext z
      unfold actualRecordPathRead markedSlotValue
      simp only [generatedMatch] at hm
      simp only [hm,if_true]
      rw [actualOrderedProductFinRange,actualAssignedKernelProduct,smul_smul,map_smul,
        smul_eq_mul]
      rw [←List.prod_toFinset _ (List.nodup_finRange n)]
      have he:(List.finRange n).toFinset=(Finset.univ:Finset (Fin n)):=by ext i;simp
      rw [he]
      rfl
    rw [hEq]
    apply Measurable.mul _ measurable_const
    apply Measurable.mul measurable_const
    apply Finset.measurable_prod
    intro i _
    cases hd:d i with
    | inl p=>simpa [actualAssignedCoeff,actualPathChoiceCoeff,hd] using ha i p
    | inr p=>
      cases p with
      | inl p=>simpa [actualAssignedCoeff,actualPathChoiceCoeff,hd] using
          (hc i p.1 p.2).div (measurable_const (a:=(h:ℂ)^2))
      | inr u=>simp only [actualAssignedCoeff,actualPathChoiceCoeff,hd];exact measurable_const
  · have hEq:(fun z=>actualRecordPathRead (a z) (c z) target h out t d)=fun _=>0:=by
      funext z
      exact actualRecordPathMismatchZero (a z) (c z) target h out t d hm
    rw [hEq]
    exact measurable_const

end
end XuGap.ActualWickGeneratedBase851
