import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace D06R121Dense

theorem small_margin :
    (199/200:ℚ)^2/(4*(22/100))-2*(101/100)^3*(9/40) > 65/100 := by norm_num

theorem split_endpoint1 :
    let r := 2*(22/100:ℚ)*(9/40)*(99/100)/(199/200)
    (199/200)*(99/100)-(187/1000)*(199/200)/(2*(22/100)*(99/100))
       -2*(101/100)^3*r > 35/100 := by norm_num

theorem split_endpoint2 :
    (199/200:ℚ)*(99/100)-(187/1000)*(9/40)/(43/100)
        -2*(101/100)^3*(43/100)>1/1000 := by norm_num

theorem quadratic_uniform (a c t T k : ℝ)
    (ht : 0<t) (htT : t≤T) (hc : 0≤c)
    (h : k≤a-c*T) : k/t≤a/t-c := by
  calc
    k/t ≤ (a-c*t)/t := by
      apply (div_le_div_iff_of_pos_right ht).2
      nlinarith [mul_nonneg hc (sub_nonneg.mpr htT)]
    _ = a/t-c := by field_simp [ne_of_gt ht]

theorem share_scale (b t : ℝ) (hb : 0<b) (h : 1/b≤t) :
    1≤b*t := by
  have hh := (div_le_iff₀ hb).1 h
  simpa [mul_comm] using hh

#print axioms small_margin
#print axioms split_endpoint1
#print axioms split_endpoint2
#print axioms quadratic_uniform
#print axioms share_scale
end D06R121Dense
