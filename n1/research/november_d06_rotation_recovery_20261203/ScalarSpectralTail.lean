import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Exp
set_option autoImplicit false
theorem reciprocal_second_difference (s x y z : ℝ)
 (hx : s+x ≠ 0) (hy : s+y ≠ 0) (hz : s+z ≠ 0)
 (hxy : x-y ≠ 0) (hxz : x-z ≠ 0) (hyz : y-z ≠ 0) :
 (1/(s+x))/((x-y)*(x-z))+
 (1/(s+y))/((y-x)*(y-z))+
 (1/(s+z))/((z-x)*(z-y)) =
 1/((s+x)*(s+y)*(s+z)) := by
 have hyx : y-x ≠ 0 := by intro h; apply hxy; linarith
 have hzx : z-x ≠ 0 := by intro h; apply hxz; linarith
 have hzy : z-y ≠ 0 := by intro h; apply hyz; linarith
 field_simp
 ring
theorem positive_scale_weight (a s x y z : ℝ) (ha : a ≠ 0)
 (hx : s+a^2*x ≠ 0) (hy : s+a^2*y ≠ 0) (hz : s+a^2*z ≠ 0) :
 a^2*s/((s+a^2*x)*(s+a^2*y)*(s+a^2*z)) =
 (s/a^2)/((s/a^2+x)*(s/a^2+y)*(s/a^2+z))/a^2 := by
 have h1 : s/a^2+x ≠ 0 := by intro h; apply hx; field_simp at h; linarith
 have h2 : s/a^2+y ≠ 0 := by intro h; apply hy; field_simp at h; linarith
 have h3 : s/a^2+z ≠ 0 := by intro h; apply hz; field_simp at h; linarith
 field_simp
theorem high_weight (a s x y z : ℝ) (ha : 0 < a) (hs : 0 < s)
 (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
 a^2*s/((s+a^2*x)*(s+a^2*y)*(s+a^2*z)) ≤ a^2/s^2 := by
 have h1 : 0 < s+a^2*x := by positivity
 have h2 : 0 < s+a^2*y := by positivity
 have h3 : 0 < s+a^2*z := by positivity
 have hm1 : s ≤ s+a^2*x := by
   exact le_add_of_nonneg_right (by positivity)
 have hm2 : s ≤ s+a^2*y := by
   exact le_add_of_nonneg_right (by positivity)
 have hm3 : s ≤ s+a^2*z := by
   exact le_add_of_nonneg_right (by positivity)
 have hp : s*s*s ≤ (s+a^2*x)*(s+a^2*y)*(s+a^2*z) :=
   mul_le_mul (mul_le_mul hm1 hm2 (le_of_lt hs) (le_of_lt h1)) hm3
    (le_of_lt hs) (by positivity)
 apply (div_le_div_iff₀ (by positivity) (by positivity)).2
 calc
   _ = a^2*(s*s*s) := by ring
   _ ≤ _ := mul_le_mul_of_nonneg_left hp (sq_nonneg a)
theorem low_weight (a s x y z : ℝ) (ha : 0 < a) (hs : 0 < s)
 (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
 a^2*s/((s+a^2*x)*(s+a^2*y)*(s+a^2*z)) ≤ s/(a^4*x*y*z) := by
 have hm1 : a^2*x ≤ s+a^2*x := by linarith
 have hm2 : a^2*y ≤ s+a^2*y := by linarith
 have hm3 : a^2*z ≤ s+a^2*z := by linarith
 have hp : (a^2*x)*(a^2*y)*(a^2*z) ≤ (s+a^2*x)*(s+a^2*y)*(s+a^2*z) :=
    mul_le_mul (mul_le_mul hm1 hm2 (by positivity) (by positivity)) hm3
      (by positivity) (by positivity)
 apply (div_le_div_iff₀ (by positivity) (by positivity)).2
 calc
   _ = s*((a^2*x)*(a^2*y)*(a^2*z)) := by ring
   _ ≤ _ := mul_le_mul_of_nonneg_left hp hs.le
#print axioms reciprocal_second_difference
#print axioms positive_scale_weight
#print axioms high_weight
#print axioms low_weight
