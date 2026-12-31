import ActualAuthorTwoBondNoiseMarginal432

/-! Actual selected author StepData residual density, exact two-link
relative product change of variables. Keep the actual conjugated second
half in the density; no centrality or changed physical predictor
assumed. The finite full pair marginal for general joint tests and
normalizer positivity are separate source bindings. -/
noncomputable section
set_option autoImplicit false
namespace YM.RG
open MeasureTheory Lattice Wilson

variable {c f : Side} {G : Gauge} (S : StepData c f)

def actualAuthorResidualDensity432 (β : ℝ) (z : G.El) : ℝ :=
  (S.penaltyZ β G)⁻¹ * S.penaltyWeight β z

def actualAuthorPairJointDensity432 (β : ℝ) (Q z w : G.El) : ℝ :=
  actualAuthorResidualDensity432 S β z *
    actualAuthorResidualDensity432 S β (Q⁻¹ * z⁻¹ * w * Q)

/-- Exact two-noise change of variables at the actual first predictor
half Q. Both Haar translations are on the same original G.probHaar.
No extra normalization; source for the literal fixed-tag retained pair
when the two physical reads are distinct. -/
theorem actualAuthorPairJointIntegral432
    (β : ℝ) (Q : G.El) (A : G.El → G.El → ℝ) :
    (∫ z : G.El, ∫ b : G.El,
      actualAuthorResidualDensity432 S β z *
        actualAuthorResidualDensity432 S β b * A z (z * (Q * b * Q⁻¹))
        ∂G.probHaar ∂G.probHaar) =
    ∫ z : G.El, ∫ w : G.El,
      actualAuthorPairJointDensity432 S β Q z w * A z w
        ∂G.probHaar ∂G.probHaar := by
  apply integral_congr_ae
  filter_upwards [] with z
  let F : G.El → ℝ := fun w =>
    actualAuthorPairJointDensity432 S β Q z w * A z w
  change _ = ∫ w : G.El, F w ∂G.probHaar
  calc
    _ = ∫ b : G.El, F ((z * Q) * b * Q⁻¹) ∂G.probHaar := by
      apply integral_congr_ae
      filter_upwards [] with b
      unfold F actualAuthorPairJointDensity432
      rw [show Q⁻¹ * z⁻¹ * ((z * Q) * b * Q⁻¹) * Q = b by group,
        show (z * Q) * b * Q⁻¹ = z * (Q * b * Q⁻¹) by group]
    _ = ∫ y : G.El, F (y * Q⁻¹) ∂G.probHaar :=
      (measurePreserving_mul_left G.probHaar (z * Q)).integral_comp
        ((Homeomorph.mulLeft (z * Q)).measurableEmbedding)
        (fun y => F (y * Q⁻¹))
    _ = ∫ w : G.El, F w ∂G.probHaar :=
      (measurePreserving_mul_right G.probHaar Q⁻¹).integral_comp
        ((Homeomorph.mulRight Q⁻¹).measurableEmbedding) F

def actualAuthorPairMarginalDensity432 (β : ℝ) (Q w : G.El) : ℝ :=
  ∫ z : G.El, actualAuthorPairJointDensity432 S β Q z w ∂G.probHaar

def actualAuthorPairFiberDensity432 (β : ℝ) (Q w z : G.El) : ℝ :=
  (actualAuthorPairMarginalDensity432 S β Q w)⁻¹ *
    actualAuthorPairJointDensity432 S β Q z w

/-- Exact fiber normalization; the genuine compact positive physical
density supplies hmass in the actual selected source. -/
theorem actualAuthorPairFiberMass432 (β : ℝ) (Q w : G.El)
    (hmass : actualAuthorPairMarginalDensity432 S β Q w ≠ 0) :
    (∫ z : G.El, actualAuthorPairFiberDensity432 S β Q w z ∂G.probHaar) = 1 := by
  unfold actualAuthorPairFiberDensity432
  rw [integral_const_mul]
  change (actualAuthorPairMarginalDensity432 S β Q w)⁻¹ *
    actualAuthorPairMarginalDensity432 S β Q w = 1
  exact inv_mul_cancel₀ hmass

/-- Conditional density times its retained marginal is exactly the
same pair joint density, not an independent reference measure. -/
theorem actualAuthorPairFiberRebind432 (β : ℝ) (Q w z : G.El)
    (hmass : actualAuthorPairMarginalDensity432 S β Q w ≠ 0) :
    actualAuthorPairMarginalDensity432 S β Q w *
      actualAuthorPairFiberDensity432 S β Q w z =
        actualAuthorPairJointDensity432 S β Q z w := by
  unfold actualAuthorPairFiberDensity432
  rw [←mul_assoc, mul_inv_cancel₀ hmass, one_mul]

end YM.RG
#print axioms YM.RG.actualAuthorPairJointIntegral432
#print axioms YM.RG.actualAuthorPairFiberMass432
#print axioms YM.RG.actualAuthorPairFiberRebind432
