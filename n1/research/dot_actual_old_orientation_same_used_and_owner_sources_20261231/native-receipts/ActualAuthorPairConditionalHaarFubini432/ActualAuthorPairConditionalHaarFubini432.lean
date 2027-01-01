import ActualAuthorPairConditionalHaarPositive432

/-! The original two independent actual residuals in iterated Haar
coordinates are the same retained-product marginal integrated against
its own normalized hidden-half fiber. The general joint physical
finite-bond marginal remains a separate source binding; this theorem
reorders only the actual product density by Fubini. -/
noncomputable section
set_option autoImplicit false
namespace YM.RG
open MeasureTheory Lattice Wilson

variable {c f : Side} {G : Gauge} (S : StepData c f)

theorem actualAuthorPairJointDensityProductCont432 (β : ℝ) (Q : G.El) :
    Continuous (fun p : G.El × G.El =>
      actualAuthorPairJointDensity432 S β Q p.1 p.2) := by
  unfold actualAuthorPairJointDensity432
  have h := actualAuthorResidualDensityCont432 (G:=G) S β
  exact (h.comp continuous_fst).mul (h.comp (by fun_prop))

/-- Continuous joint physical tests are integrable for the exact
positive compact product density, with no new probability law. -/
theorem actualAuthorPairJointTestIntegrable432
    (β : ℝ) (Q : G.El) (A : G.El → G.El → ℝ)
    (hA : Continuous (fun p : G.El × G.El => A p.1 p.2)) :
    Integrable
      (fun p : G.El × G.El => actualAuthorPairJointDensity432 S β Q p.1 p.2 *
        A p.1 p.2)
      (G.probHaar.prod G.probHaar) :=
  ((actualAuthorPairJointDensityProductCont432 S β Q).mul hA).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Exact fiber decomposition for an integrable joint test, not just
a separable pair test. Both original Haar integrations occur once. -/
theorem actualAuthorPairConditionalIntegral432
    (β : ℝ) (Q : G.El) (A : G.El → G.El → ℝ)
    (hA : Integrable
      (fun p : G.El × G.El => actualAuthorPairJointDensity432 S β Q p.1 p.2 *
        A p.1 p.2)
      (G.probHaar.prod G.probHaar)) :
    (∫ z : G.El, ∫ b : G.El,
      actualAuthorResidualDensity432 S β z *
        actualAuthorResidualDensity432 S β b * A z (z * (Q * b * Q⁻¹))
          ∂G.probHaar ∂G.probHaar) =
      ∫ w : G.El, actualAuthorPairMarginalDensity432 S β Q w *
        (∫ z : G.El, actualAuthorPairFiberDensity432 S β Q w z * A z w
          ∂G.probHaar) ∂G.probHaar := by
  rw [actualAuthorPairJointIntegral432 S β Q A]
  rw [integral_integral_swap hA]
  apply integral_congr_ae
  filter_upwards [] with w
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [← mul_assoc, actualAuthorPairFiberRebindOfActual432]

theorem actualAuthorPairConditionalIntegralContinuous432
    (β : ℝ) (Q : G.El) (A : G.El → G.El → ℝ)
    (hA : Continuous (fun p : G.El × G.El => A p.1 p.2)) :
    (∫ z : G.El, ∫ b : G.El,
      actualAuthorResidualDensity432 S β z *
        actualAuthorResidualDensity432 S β b * A z (z * (Q * b * Q⁻¹))
          ∂G.probHaar ∂G.probHaar) =
      ∫ w : G.El, actualAuthorPairMarginalDensity432 S β Q w *
        (∫ z : G.El, actualAuthorPairFiberDensity432 S β Q w z * A z w
          ∂G.probHaar) ∂G.probHaar :=
  actualAuthorPairConditionalIntegral432 S β Q A
    (actualAuthorPairJointTestIntegrable432 S β Q A hA)

end YM.RG
#print axioms YM.RG.actualAuthorPairConditionalIntegral432
#print axioms YM.RG.actualAuthorPairConditionalIntegralContinuous432
