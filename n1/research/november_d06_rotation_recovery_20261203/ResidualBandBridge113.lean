import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite pole scaling for a signed slab band. Original reflection transfer,
slab extension, clock localization and residual geometry are analytical inputs. -/
open scoped BigOperators
namespace D06R113Bridge

theorem scaled_pole (s z star : ℝ) (hs : s ≠ 0) (hstar : star ≠ 0)
    (hz : s+z ≠ 0) :
    (1/s) * ((s/star)/(s/star+z/star)) = 1/(s+z) := by
  have hsum : s/star+z/star ≠ 0 := by
    rw [← add_div]
    exact div_ne_zero hz hstar
  field_simp [hs,hstar,hz,hsum]

theorem signed_band_weight (q s b : ℝ) (d N : ℕ)
    (hq0 : 0<q) (hq1 : q≤1) (hS : 0<s) (hB : 0≤b) :
    (1/q^(d+1)) * (1-q^N) * (1-q^2) * b/s ≥ 0 := by
  have hN : 0≤1-q^N := sub_nonneg.mpr (pow_le_one₀ (le_of_lt hq0) hq1)
  have h2 : 0≤1-q^2 := sub_nonneg.mpr (pow_le_one₀ (le_of_lt hq0) hq1)
  positivity

theorem positive_band_lower (val mass lb : ℝ)
    (hm : 0 ≤ mass) (hf : lb ≤ val) :
    lb * mass ≤ val * mass := mul_le_mul_of_nonneg_right hf hm

#print axioms scaled_pole
#print axioms signed_band_weight
#print axioms positive_band_lower
end D06R113Bridge
