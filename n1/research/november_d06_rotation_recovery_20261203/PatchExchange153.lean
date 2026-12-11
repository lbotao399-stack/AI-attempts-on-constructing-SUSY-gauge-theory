import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite two-point bridge orbit, not a Wilson typicality statement. -/
namespace WilsonD06.PatchExchange153

noncomputable def rb (d e x y : ℝ) := (d*x+e*y)/(d+e)

theorem rb_sym (d e x y : ℝ) : rb d e x y = rb e d y x := by
  unfold rb
  rw [add_comm d e,add_comm (d*x) (e*y)]

theorem rb_mass (d e x y : ℝ) (h : d+e ≠ 0) :
    d * rb d e x y + e * rb e d y x = d*x+e*y := by
  rw [← rb_sym d e x y, ← add_mul]
  unfold rb
  field_simp

theorem bridge_parities (a b c d : ℝ) :
    (a+b)*(c+d)+(a-b)*(c-d) = 2*(a*c+b*d) := by ring

theorem signed_flux_debit (u v : ℝ) (h : v ≤ u) :
    u+v-|u-v|=2*v := by rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring

theorem certificate (d e x y theta : ℝ) (hd : 0<d+e)
    (h : |d*x+e*y| ≤ (1-theta)*(d+e)) :
    |rb d e x y| ≤ 1-theta := by
  unfold rb
  rw [abs_div, abs_of_pos hd]
  exact (div_le_iff₀ hd).2 h

theorem strong_bits (l : ℝ) : (1+l)^2-(1-l)^2=4*l := by ring
theorem soft_bits (l : ℝ) : (1+l)^2+(1-l)^2=2*(1+l^2) := by ring

#print axioms rb_sym
#print axioms rb_mass
#print axioms bridge_parities
#print axioms signed_flux_debit
#print axioms certificate
#print axioms strong_bits
#print axioms soft_bits
end WilsonD06.PatchExchange153

namespace WilsonD06.AdjointAnnuli153
theorem physical_reserve : 4*(109845/64000:ℚ)-6=2769/3200 := by norm_num
theorem conditional_center (g a b x y : ℝ) (hg : g ≠ 0) :
    (a-b)/g - ((-x)/g)*((-y)/g) = (a-b)/g - x*y/g^2 := by
  field_simp
theorem constant_fiber_normalization (n w z : ℝ) (hn : n ≠ 0) (hz : z ≠ 0) :
    n*w/(n*z) = w/z := by field_simp
#print axioms physical_reserve
#print axioms conditional_center
#print axioms constant_fiber_normalization
end WilsonD06.AdjointAnnuli153
