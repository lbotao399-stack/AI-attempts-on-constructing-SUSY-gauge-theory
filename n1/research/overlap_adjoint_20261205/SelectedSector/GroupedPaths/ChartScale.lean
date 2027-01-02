import GroupedPaths.ChartInverse

/-! The scale includes the fixed strip, path and multiplicity constants. The smallness condition is uniform in the period and accumulated width. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators

structure SmallChart (t δ : ℝ) : Prop where
  one : 1 ≤ t
  nn : 0 ≤ δ
  small : δ*t^18 ≤ 1/64

variable {t δ : ℝ} (h : SmallChart t δ)
include h

theorem SmallChart.pos : 0 < t := zero_lt_one.trans_le h.one

theorem SmallChart.mono {i j : ℕ} (le : i ≤ j) : δ*t^i ≤ δ*t^j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one le) h.nn

theorem SmallChart.bound {i : ℕ} (le : i ≤ 18) : δ*t^i ≤ 1/64 :=
  (h.mono le).trans h.small

theorem SmallChart.factor {i j : ℕ} (hi : i ≤ 18) :
    64 * δ * t^i ≤ t^j := by
  have h1 := h.bound hi
  linarith only [h1, one_le_pow₀ h.one (n := j)]

theorem SmallChart.defect : 6 * δ * t^11 ≤ 1/2 := by
  linarith only [h.bound (show 11 ≤ 18 by decide)]

theorem SmallChart.fine : 40 * δ * t^16 ≤ 1/t^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos h.pos)]
  have e : 40 * δ * t^16 * t^2 = 40 * (δ*t^18) := by ring
  rw [e]
  linarith only [h.small]

theorem SmallChart.inverse_cap :
    (2*t^5)/(1 - 6 * δ * t^11) ≤ 4*t^5 := by
  have ht := h.pos
  apply (div_le_iff₀ (by linarith only [h.defect] : 0 < 1 - 6 * δ * t^11)).mpr
  linarith only [mul_le_mul_of_nonneg_left h.defect (show 0 ≤ t^5 by positivity)]

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.SmallChart
#print axioms XuGap.GroupedPaths.SmallChart.pos
#print axioms XuGap.GroupedPaths.SmallChart.mono
#print axioms XuGap.GroupedPaths.SmallChart.bound
#print axioms XuGap.GroupedPaths.SmallChart.factor
#print axioms XuGap.GroupedPaths.SmallChart.defect
#print axioms XuGap.GroupedPaths.SmallChart.fine
#print axioms XuGap.GroupedPaths.SmallChart.inverse_cap
