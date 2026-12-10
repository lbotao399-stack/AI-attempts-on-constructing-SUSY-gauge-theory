import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace D06R120SoftSecond

theorem second_drop (s x y z : ℝ) (hx : 0<s+x) (hy : 0<s+y)
    (hz : 0<s+z) (hzy : y<z) :
    (1/(s+x)-1/(s+y))-(y-x)/(z-y)*(1/(s+y)-1/(s+z)) =
    (y-x)*(z-x)/((s+x)*(s+y)*(s+z)) := by
  field_simp [ne_of_gt hx, ne_of_gt hy, ne_of_gt hz, ne_of_gt (sub_pos.mpr hzy)]
  ring

theorem positive_second_drop (s x y z c : ℝ) (hx : 0<s+x)
    (hxy : x≤y) (hyz : y≤z) (hc : 0≤c) :
    0≤c*((y-x)*(z-x)/((s+x)*(s+y)*(s+z))) := by
  have hy : 0<s+y := by linarith
  have hz : 0<s+z := by linarith
  exact mul_nonneg hc (div_nonneg (mul_nonneg (sub_nonneg.mpr hxy)
    (sub_nonneg.mpr (hxy.trans hyz))) (by positivity))

theorem stencil_zero (r : ℝ) : 1-(1+r)+r=0 := by ring

theorem exact_first_clock (x y z : ℝ) (h : y<z) :
    (1-x/2)-(1+(y-x)/(z-y))*(1-y/2)+(y-x)/(z-y)*(1-z/2)=0 := by
  field_simp [ne_of_gt (sub_pos.mpr h)]
  ring

theorem second_below_first (s x y z : ℝ) (hx : 0<s+x) (hxy : x≤y) (hyz : y≤z) :
    (y-x)*(z-x)/((s+x)*(s+y)*(s+z)) ≤ (y-x)/((s+x)*(s+y)) := by
  have hy : 0<s+y := by linarith
  have hz : 0<s+z := by linarith
  have hden : 0<(s+x)*(s+y) := mul_pos hx hy
  have hratio : (z-x)/(s+z) ≤ 1 := (div_le_iff₀ hz).2 (by linarith)
  calc
    (y-x)*(z-x)/((s+x)*(s+y)*(s+z)) =
      ((y-x)/((s+x)*(s+y)))*((z-x)/(s+z)) := by
        field_simp [ne_of_gt hx, ne_of_gt hy, ne_of_gt hz]
    _ ≤ ((y-x)/((s+x)*(s+y)))*1 :=
      mul_le_mul_of_nonneg_left hratio (div_nonneg (sub_nonneg.mpr hxy) hden.le)
    _ = _ := by ring

theorem uv_ratio (s x y z : ℝ) (hs : 0<s) (hx : 0≤x) (hxy : x≤y) (hyz : y≤z) :
    s*(y-x)*(z-x)/((s+x)*(s+y)*(s+z)) ≤ (y-x)*(z-x)/s^2 := by
  have hy : 0≤y := hx.trans hxy
  have hz : 0≤z := hy.trans hyz
  have hd : 0 < (s+x)*(s+y)*(s+z) := by positivity
  have hp : 0 ≤ (y-x)*(z-x) := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (hxy.trans hyz))
  have hlo : s^3≤(s+x)*(s+y)*(s+z) := by
    calc
      s^3 = s*s*s := by ring
      _ ≤ (s+x)*(s+y)*(s+z) := by gcongr <;> linarith
  apply (div_le_div_iff₀ hd (sq_pos_of_pos hs)).2
  calc
    s*(y-x)*(z-x)*s^2 = ((y-x)*(z-x))*s^3 := by ring
    _ ≤ ((y-x)*(z-x))*((s+x)*(s+y)*(s+z)) := mul_le_mul_of_nonneg_left hlo hp

#print axioms second_drop
#print axioms positive_second_drop
#print axioms stencil_zero
#print axioms exact_first_clock
#print axioms second_below_first
#print axioms uv_ratio
end D06R120SoftSecond
