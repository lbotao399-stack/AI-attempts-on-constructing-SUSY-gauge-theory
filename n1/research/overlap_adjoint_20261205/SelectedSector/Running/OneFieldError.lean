import SelectedSector.FitBoundary

/-! The one-field thermal screening error after division by V q².
Bound the whole finite mesh tail before removing either regulator.
No volume-dependent constant enters the geometric estimate. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000


theorem response_error (j : ℕ) {r : ℝ} (hr : (2:ℝ)^j ≤ r) :
    (1 + Real.log r) / r ≤ 2 * (3/4:ℝ)^j := by
  have h : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hsq : 0 < Real.sqrt r := Real.sqrt_pos.mpr h
  have hlog := Real.log_le_sub_one_of_pos hsq
  rw [Real.log_sqrt h.le] at hlog
  have hk : (4/3:ℝ)^j ≤ Real.sqrt r := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (4/3)^2) (by norm_num) _).trans hr
  have hm : (Real.sqrt r)⁻¹ ≤ (3/4:ℝ)^j := by
    have he := one_div_le_one_div_of_le (by positivity) hk
    rw [one_div,one_div,← inv_pow, show (4/3:ℝ)⁻¹ = 3/4 by norm_num] at he
    exact he
  calc
    _ ≤ 2 * (Real.sqrt r)⁻¹ := by
      apply (div_le_iff₀ h).mpr
      rw [show 2 * (Real.sqrt r)⁻¹ * r = 2 * Real.sqrt r by
        calc
          _ = 2 * (Real.sqrt r)⁻¹ * (Real.sqrt r * Real.sqrt r) := by
            rw [Real.mul_self_sqrt h.le]
          _ = _ := by rw [← mul_assoc,mul_assoc 2,inv_mul_cancel₀ hsq.ne',mul_one]]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by norm_num)

theorem response_sum (n : ℕ) {r : ℕ → ℝ} (hr : ∀ j < n, (2:ℝ)^j ≤ r j) :
    ∑ j ∈ Finset.range n, (1 + Real.log (r j)) / r j ≤ 8 := by
  apply le_trans (Finset.sum_le_sum (s := Finset.range n)
    (fun j hj => response_error j (hr j (Finset.mem_range.mp hj))))
  rw [← Finset.mul_sum,geom_sum_eq (by norm_num : (3/4:ℝ) ≠ 1)]
  rw [show 2 * (((3/4:ℝ)^n - 1) / (3/4 - 1)) = 8 - 8*(3/4:ℝ)^n by ring]
  exact sub_le_self _ (by positivity)

#print axioms XuGap.SelectedSector.response_error
#print axioms XuGap.SelectedSector.response_sum
end XuGap.SelectedSector
