import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Native prepared chart receiver: actual Bid.Comptroller, Floor.uniform and
PriceGap supply the energy and normal equations; no raw link covariance bound. -/
namespace ActualPreparedJointCovariance432
open RealInnerProductSpace
open scoped InnerProductSpace
variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

theorem actualPricedRowProjection (R : E →ₗ[ℝ] F) (a : F) (u : E)
    (hn : ∀ v : E, ⟪R u, R v⟫_ℝ = ⟪a, R v⟫_ℝ) :
    ‖R u‖ ≤ ‖a‖ ∧ 0 ≤ ⟪a, R u⟫_ℝ ∧ ⟪a, R u⟫_ℝ ≤ ‖a‖^2 := by
  have hh : ‖R u‖^2 = ⟪a, R u⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, hn u]
  have hc := real_inner_le_norm a (R u)
  have hnorm : ‖R u‖ ≤ ‖a‖ := by
    by_contra! h
    have hpos : 0 < ‖R u‖ := lt_of_le_of_lt (norm_nonneg a) h
    nlinarith [mul_pos hpos (sub_pos.mpr h)]
  refine ⟨hnorm, ?_, ?_⟩
  · rw [← hh]; positivity
  · rw [← hh]; gcongr

theorem actualNativeCurvatureAndCropVariance
    (D : E →ₗ[ℝ] F) (T : E →ₗ[ℝ] G)
    (a : F) (b : G) (u : E) (η : ℝ)
    (hη : 0 < η)
    (he : η*‖D u‖^2 + ‖T u‖^2 ≤ ⟪a, D u⟫_ℝ) :
    0 ≤ ⟪a, D u⟫_ℝ ∧
    η*⟪a, D u⟫_ℝ ≤ ‖a‖^2 ∧
    η*(⟪b, T u⟫_ℝ)^2 ≤ ‖a‖^2 * ‖b‖^2 := by
  let q := ⟪a, D u⟫_ℝ
  have hD0 : 0 ≤ ‖D u‖^2 := sq_nonneg _
  have hT0 : 0 ≤ ‖T u‖^2 := sq_nonneg _
  have hq : 0 ≤ q := (by positivity : 0 ≤ η * ‖D u‖^2 + ‖T u‖^2).trans he
  have hdq : η*‖D u‖^2 ≤ q := by dsimp [q]; linarith
  have htq : ‖T u‖^2 ≤ q := by dsimp [q]; nlinarith [mul_nonneg hη.le hD0]
  have hc := real_inner_le_norm a (D u)
  have hs : q^2 ≤ ‖a‖^2 * ‖D u‖^2 := by
    change q ≤ ‖a‖ * ‖D u‖ at hc
    calc
      q^2 ≤ (‖a‖ * ‖D u‖)^2 := by gcongr
      _ = ‖a‖^2 * ‖D u‖^2 := mul_pow .. 
  have hp : q*(η*q) ≤ q*‖a‖^2 := by
    have h1 := mul_le_mul_of_nonneg_left hs hη.le
    have h2 := mul_le_mul_of_nonneg_left hdq (sq_nonneg ‖a‖)
    nlinarith only [h1,h2]
  have hh : η*q ≤ ‖a‖^2 := by
    by_cases h : q = 0
    · rw [h, mul_zero]; positivity
    · by_contra! hb
      have hpos : 0 < q := lt_of_le_of_ne hq (Ne.symm h)
      nlinarith [mul_pos hpos (sub_pos.mpr hb)]
  have hm : (⟪b,T u⟫_ℝ)^2 ≤ ‖b‖^2*‖T u‖^2 := by
    have hz := abs_real_inner_le_norm b (T u)
    calc
      (⟪b,T u⟫_ℝ)^2 = |⟪b,T u⟫_ℝ|^2 := by rw [sq_abs]
      _ ≤ (‖b‖*‖T u‖)^2 := by gcongr
      _ = _ := mul_pow ..
  refine ⟨hq, hh, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hm hη.le
  have h2 := mul_le_mul_of_nonneg_left htq (sq_nonneg ‖b‖)
  have h3 := mul_le_mul_of_nonneg_left h2 hη.le
  have h4 := mul_le_mul_of_nonneg_left hh (sq_nonneg ‖b‖)
  nlinarith only [h1,h3,h4]

end ActualPreparedJointCovariance432
#print axioms ActualPreparedJointCovariance432.actualPricedRowProjection
#print axioms ActualPreparedJointCovariance432.actualNativeCurvatureAndCropVariance
