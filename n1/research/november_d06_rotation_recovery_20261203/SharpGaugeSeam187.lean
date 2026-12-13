import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/- Exact finite algebra for the envelope/variation comparison only. -/
namespace D06SharpGaugeSeam187
theorem pointwise_signed_slack (p m : ℚ) (h : p ≤ m) :
    |m-p| = m-p := abs_of_nonneg (sub_nonneg.mpr h)

theorem normalized_density_triangle (p m z zs : ℚ)
    (hp : p ≤ m) (hm : 0 ≤ m) (hz : 0 < z) (hzs : 0 < zs)
    (h : z ≤ zs) :
    |p/z-m/zs| ≤ (m/z-p/z)+(m/z-m/zs) := by
  have h1 : p/z ≤ m/z := (div_le_div_iff_of_pos_right hz).mpr hp
  have h2 : m/zs ≤ m/z := (div_le_div_iff₀ hzs hz).mpr (mul_le_mul_of_nonneg_left h hm)
  calc
    _ = |(p/z-m/z)+(m/z-m/zs)| := by ring_nf
    _ ≤ |p/z-m/z|+|m/z-m/zs| := abs_add_le _ _
    _ = _ := by rw [abs_of_nonpos (sub_nonpos.mpr h1),
                      abs_of_nonneg (sub_nonneg.mpr h2)]; ring

theorem two_normalization_slacks (z zs : ℚ) (hz : z ≠ 0) :
    (zs-z)/z+(zs/z-1)=2*(zs/z-1) := by field_simp; ring

theorem one_pair_floor (s u : ℚ) :
    (s≤u → max s u = u) ∧ (u≤s → max s u = s) :=
  ⟨max_eq_right, max_eq_left⟩

#print axioms pointwise_signed_slack
#print axioms normalized_density_triangle
#print axioms two_normalization_slacks
#print axioms one_pair_floor
end D06SharpGaugeSeam187
