import FourierPrice
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Overlap.GraphCondition
set_option maxHeartbeats 1000000


variable {v : ℝ}

theorem vacuum_range (h : |v-1| ≤ 1/2) : 1/2 ≤ v ∧ v ≤ 3/2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> linarith

theorem vacuum_pos (h : |v-1| ≤ 1/2) : 0 < v :=
  lt_of_lt_of_le (by norm_num) (vacuum_range h).1

theorem vacuum_inv (h : |v-1| ≤ 1/2) : |v⁻¹| ≤ 2 := by
  have hv := vacuum_pos h
  rw [abs_of_pos (inv_pos.mpr hv), inv_le_comm₀ hv (by norm_num)]
  simpa [one_div] using (vacuum_range h).1

theorem inverse_error (h : |v-1| ≤ 1/2) : |v⁻¹-1| ≤ 2*|v-1| := by
  have hv := (vacuum_pos h).ne'
  rw [show v⁻¹-1 = v⁻¹*(1-v) by field_simp, abs_mul, abs_sub_comm 1 v]
  exact mul_le_mul_of_nonneg_right (vacuum_inv h) (abs_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem restores_value (h : |v-1| ≤ 1/2) (x : E) :
    v • (v⁻¹ • x) = x := by
  rw [smul_smul, mul_inv_cancel₀ (vacuum_pos h).ne', one_smul]

theorem absolute_bound (h : |v-1| ≤ 1/2) (x : E) :
    ‖v⁻¹ • x‖ ≤ 2*‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (vacuum_inv h) (norm_nonneg _)

theorem change_vacuum (h : |v-1| ≤ 1/2) (x : E) :
    ‖v⁻¹ • x - x‖ ≤ 2*|v-1| * ‖x‖ := by
  rw [show v⁻¹ • x - x = (v⁻¹-1) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (inverse_error h) (norm_nonneg _)

theorem compare_vacuum (h : |v-1| ≤ 1/2) (x y : E) :
    ‖v⁻¹ • x - v⁻¹ • y‖ ≤ 2*‖x-y‖ := by
  rw [← smul_sub]
  exact absolute_bound h _

open Finset

variable {X : Type*}

theorem signed_test (s : Finset X) (w p f : X → ℝ)
    (h : ∀ i ∈ s, |w i - 1| ≤ 1/2) :
    ∑ i ∈ s, f i * (w i)⁻¹ * p i * w i = ∑ i ∈ s, f i * p i := by
  refine sum_congr rfl (fun i hi => ?_)
  have hw := (vacuum_pos (h i hi)).ne'
  field_simp

/-- Source at a zero of a microscopic weight survives graph averaging. -/
theorem saturation (p q w : ℝ) (hw : 0 < w) :
    ((p+q)/(0+w))*w = p+q ∧ (p/0)*0 + (q/w)*w = q := by
  simp [hw.ne']

omit [NormedSpace ℝ E] in
theorem rare_set (s : Finset X) (w : X → ℝ) (e : X → E)
    {δ : ℝ} (hd : 0 ≤ δ)
    (hw : ∀ i ∈ s, 1/2 ≤ w i) (he : ∀ i ∈ s, ‖e i‖ ≤ δ) :
    ‖∑ i ∈ s, e i‖ ≤ 2*δ * ∑ i ∈ s, w i := by
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun i hi => (he i hi).trans ?_))
  nlinarith [mul_le_mul_of_nonneg_left (hw i hi) hd]

#print axioms Overlap.GraphCondition.vacuum_range
#print axioms Overlap.GraphCondition.vacuum_pos
#print axioms Overlap.GraphCondition.vacuum_inv
#print axioms Overlap.GraphCondition.inverse_error
#print axioms Overlap.GraphCondition.restores_value
#print axioms Overlap.GraphCondition.absolute_bound
#print axioms Overlap.GraphCondition.change_vacuum
#print axioms Overlap.GraphCondition.compare_vacuum
#print axioms Overlap.GraphCondition.signed_test
#print axioms Overlap.GraphCondition.saturation
#print axioms Overlap.GraphCondition.rare_set

end Overlap.GraphCondition
