import ActualAuthorPairConditionalHaar432

/-! Literal compact positive actual StepData density removes the
normalizer-nonzero premise from the previous true Haar fiber source.
The exact donor is YM/RG/Block penaltyWeight_cont and penaltyZ_pos.
No changed kernel, no independent fit. -/
noncomputable section
set_option autoImplicit false
namespace YM.RG
open MeasureTheory Lattice Wilson Set

variable {c f : Side} {G : Gauge} (S : StepData c f)

theorem actualAuthorResidualDensityPos432 (β : ℝ) (z : G.El) :
    0 < actualAuthorResidualDensity432 S β z := by
  unfold actualAuthorResidualDensity432
  exact mul_pos (inv_pos.mpr (S.penaltyZ_pos (G:=G) β))
    (Real.exp_pos _)

theorem actualAuthorResidualDensityCont432 (β : ℝ) :
    Continuous (actualAuthorResidualDensity432 (G:=G) S β) := by
  unfold actualAuthorResidualDensity432
  exact continuous_const.mul (S.penaltyWeight_cont (G:=G) β)

theorem actualAuthorPairJointDensityPos432 (β : ℝ) (Q z w : G.El) :
    0 < actualAuthorPairJointDensity432 S β Q z w := by
  unfold actualAuthorPairJointDensity432
  exact mul_pos (actualAuthorResidualDensityPos432 S β z)
    (actualAuthorResidualDensityPos432 S β _)

theorem actualAuthorPairJointDensityCont432 (β : ℝ) (Q w : G.El) :
    Continuous (fun z : G.El => actualAuthorPairJointDensity432 S β Q z w) := by
  unfold actualAuthorPairJointDensity432
  have h := actualAuthorResidualDensityCont432 (G:=G) S β
  exact h.mul (h.comp (by fun_prop))

/-- This is exactly the same positivity proof as the original
StepData.penaltyZ_pos, applied to the genuine product of two strictly
positive continuous translates, on the same compact physical group. -/
theorem actualAuthorPairMarginalDensityPos432 (β : ℝ) (Q w : G.El) :
    0 < actualAuthorPairMarginalDensity432 S β Q w := by
  let J : G.El → ℝ := fun z => actualAuthorPairJointDensity432 S β Q z w
  have hp (z : G.El) : 0 < J z := actualAuthorPairJointDensityPos432 S β Q z w
  have hi : Integrable J G.probHaar :=
    (actualAuthorPairJointDensityCont432 S β Q w).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change 0 < ∫ z : G.El, J z ∂G.probHaar
  apply (integral_pos_iff_support_of_nonneg (fun z => (hp z).le) hi).2
  rw [show Function.support J = univ from Set.eq_univ_of_forall fun z => (hp z).ne']
  simp

theorem actualAuthorPairFiberMassOfActual432 (β : ℝ) (Q w : G.El) :
    (∫ z : G.El, actualAuthorPairFiberDensity432 S β Q w z ∂G.probHaar) = 1 :=
  actualAuthorPairFiberMass432 S β Q w (actualAuthorPairMarginalDensityPos432 S β Q w).ne'

theorem actualAuthorPairFiberRebindOfActual432 (β : ℝ) (Q w z : G.El) :
    actualAuthorPairMarginalDensity432 S β Q w *
      actualAuthorPairFiberDensity432 S β Q w z =
        actualAuthorPairJointDensity432 S β Q z w :=
  actualAuthorPairFiberRebind432 S β Q w z (actualAuthorPairMarginalDensityPos432 S β Q w).ne'

end YM.RG
#print axioms YM.RG.actualAuthorPairMarginalDensityPos432
#print axioms YM.RG.actualAuthorPairFiberMassOfActual432
#print axioms YM.RG.actualAuthorPairFiberRebindOfActual432
