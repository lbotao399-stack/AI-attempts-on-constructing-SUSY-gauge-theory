import XuGap.Sprint07PathObserver
import Mathlib.Tactic.FieldSimp

/-!
For each fixed choice of earlier digits and order the last uniform
four-dimensional digit partitions the sites. The equivariance of the
transport does not enter the counting argument.
-/
noncomputable section
namespace XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01

variable {n m L : ℕ} {A : Type*} [Fintype A]
  (child : A → Site m × Site L ≃ Site n) (w : A → ℝ)

/-- A single averaging step with arbitrary distribution on earlier
choices and the exact uniform last digit. -/
def stepWeight (r : Site m) (a : Site n × (A × Site L)) : ℝ :=
  if a.1 = child a.2.1 (r, a.2.2) then w a.2.1 / (L : ℝ)^4 else 0

omit [Fintype A] in
theorem step_nonneg (hw : ∀ a, 0 ≤ w a) (r : Site m) (a : Site n × (A × Site L)) :
    0 ≤ stepWeight child w r a := by
  unfold stepWeight
  split
  · exact div_nonneg (hw _) (by positivity)
  · exact le_rfl

theorem step_row (hL : 0 < L) (hw : ∑ a, w a = 1) (r : Site m) :
    ∑ a, stepWeight child w r a = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [stepWeight, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type, ← hw]
  apply Finset.sum_congr rfl
  intro a _
  have hc : Fintype.card (Site L) = L^4 := by
    simp only [Site, Fintype.card_prod, Fintype.card_fin]
    ring
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, Nat.cast_pow]
  have hn : (L : ℝ) ≠ 0 := by positivity
  field_simp

theorem step_column (hL : 0 < L) (hw : ∑ a, w a = 1) (x : Site n) :
    (L : ℝ)^4 * (∑ r, ∑ a, stepWeight child w r (x, a)) = 1 := by
  simp_rw [Fintype.sum_prod_type (fun a : A × Site L => stepWeight child w _ (x, a))]
  rw [Finset.sum_comm, Finset.mul_sum, ← hw]
  apply Finset.sum_congr rfl
  intro a _
  have he : (∑ r, ∑ d, stepWeight child w r (x, (a, d))) =
      ∑ y : Site n, if x = y then w a / (L : ℝ)^4 else 0 := by
    rw [← Fintype.sum_prod_type', ← (child a).sum_comp]
    rfl
  rw [he, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hn : (L : ℝ) ≠ 0 := by positivity
  field_simp

end XuGap.Sprint07.Actual

#print axioms XuGap.Sprint07.Actual.stepWeight
#print axioms XuGap.Sprint07.Actual.step_nonneg
#print axioms XuGap.Sprint07.Actual.step_row
#print axioms XuGap.Sprint07.Actual.step_column
