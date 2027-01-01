import ActualAuthorPairConditionalHaarPositive432

/-! Actual gauge price is conjugation invariant in the original
faithful defining representation. This discharges the Q dependence
of the true residual pair density, but retains Q in reconstructing
the second actual raw half from the hidden and retained coordinates. -/
noncomputable section
set_option autoImplicit false
namespace YM.RG
open MeasureTheory Lattice Wilson

variable {c f : Side} {G : Gauge} (S : StepData c f)

theorem actualAuthorResidualDensityConj432
    (β : ℝ) (q z : G.El) :
    actualAuthorResidualDensity432 S β (q*z*q⁻¹) =
      actualAuthorResidualDensity432 S β z := by
  unfold actualAuthorResidualDensity432 StepData.penaltyWeight
  rw [G.price_conj]

theorem actualAuthorPairJointCentral432 (β : ℝ) (Q z w : G.El) :
    actualAuthorPairJointDensity432 S β Q z w =
      actualAuthorResidualDensity432 S β z *
        actualAuthorResidualDensity432 S β (z⁻¹*w) := by
  unfold actualAuthorPairJointDensity432
  rw [show Q⁻¹*z⁻¹*w*Q = Q⁻¹*(z⁻¹*w)*(Q⁻¹)⁻¹ by group,
    actualAuthorResidualDensityConj432]

theorem actualAuthorPairMarginalCentral432
    (β : ℝ) (Q w : G.El) :
    actualAuthorPairMarginalDensity432 S β Q w =
      ∫ z : G.El,actualAuthorResidualDensity432 S β z *
        actualAuthorResidualDensity432 S β (z⁻¹*w) ∂G.probHaar := by
  unfold actualAuthorPairMarginalDensity432
  simp_rw [actualAuthorPairJointCentral432]

theorem actualAuthorPairFiberCentral432
    (β : ℝ) (Q w z : G.El) :
    actualAuthorPairFiberDensity432 S β Q w z =
      (∫ u : G.El,actualAuthorResidualDensity432 S β u *
        actualAuthorResidualDensity432 S β (u⁻¹*w) ∂G.probHaar)⁻¹ *
      (actualAuthorResidualDensity432 S β z *
        actualAuthorResidualDensity432 S β (z⁻¹*w)) := by
  unfold actualAuthorPairFiberDensity432
  rw [actualAuthorPairMarginalCentral432,actualAuthorPairJointCentral432]

/-- Exact reconstruction of the actual second raw residual from its
first noise, retained relative product, and original first predictor
half. The centrality result above does not delete this conjugation. -/
theorem actualAuthorPairSecondResidualReconstruct432
    (Q z b : G.El) :
    b = Q⁻¹*z⁻¹*(z*(Q*b*Q⁻¹))*Q := by group

end YM.RG
#print axioms YM.RG.actualAuthorPairFiberCentral432
#print axioms YM.RG.actualAuthorPairSecondResidualReconstruct432
