import ActualAuthorDoubledNoiseProduct432

/-! Literal two distinct bond residual moments of the selected author
StepData noise. No assertion about independence of arbitrary overlapping
path observables or after changing predictor/tag. -/
noncomputable section
set_option autoImplicit false
namespace YM.RG
open MeasureTheory Lattice Wilson
open scoped BigOperators

variable {c f : Side} {G : Gauge} (S : StepData c f)

def actualAuthorResidualMoment432 (β : ℝ) (a : G.El → ℝ) : ℝ :=
  ∫ z : G.El, (S.penaltyZ β G)⁻¹ * S.penaltyWeight β z * a z ∂G.probHaar

lemma actualAuthorResidualMomentOne432 (β : ℝ) :
    actualAuthorResidualMoment432 S β (fun _ : G.El => 1) = 1 := by
  unfold actualAuthorResidualMoment432
  simp only [mul_one, integral_const_mul]
  change (S.penaltyZ β G)⁻¹ * S.penaltyZ β G = 1
  exact inv_mul_cancel₀ (S.penaltyZ_pos (G:=G) β).ne'

theorem actualAuthorTwoBondResidualMarginal432
    (β : ℝ) (Q : Config G c) (e e' : Edge (Site c)) (hne : e ≠ e')
    (a b : G.El → ℝ) :
    (∫ V : Config G c, S.noise β Q V *
        (a (V e * (Q e)⁻¹) * b (V e' * (Q e')⁻¹)) ∂prior G c) =
      actualAuthorResidualMoment432 S β a * actualAuthorResidualMoment432 S β b := by
  classical
  let A := fun i : Edge (Site c) => fun z : G.El =>
    (if i = e then a z else 1) * (if i = e' then b z else 1)
  have hprod (V : Config G c) :
      (∏ i : Edge (Site c), A i (V i * (Q i)⁻¹)) =
        a (V e * (Q e)⁻¹) * b (V e' * (Q e')⁻¹) := by
    unfold A
    rw [Finset.prod_mul_distrib]
    rw [Fintype.prod_ite_eq', Fintype.prod_ite_eq']
  have hmoment (i : Edge (Site c)) :
      actualAuthorResidualMoment432 S β (A i) =
        (if i = e then actualAuthorResidualMoment432 S β a else 1) *
        (if i = e' then actualAuthorResidualMoment432 S β b else 1) := by
    by_cases he : i = e
    · have he' : i ≠ e' := fun hh => hne (he.symm.trans hh)
      simp [A, he, hne]
    · by_cases he' : i = e'
      · simp [A, he', Ne.symm hne]
      · simp [A, he, he', actualAuthorResidualMomentOne432]
  simp_rw [← hprod]
  rw [actualAuthorBlockResidualProductIntegral432 S β Q A]
  change (∏ i : Edge (Site c), actualAuthorResidualMoment432 S β (A i)) = _
  simp_rw [hmoment]
  rw [Finset.prod_mul_distrib]
  rw [Fintype.prod_ite_eq', Fintype.prod_ite_eq']

end YM.RG
#print axioms YM.RG.actualAuthorTwoBondResidualMarginal432
