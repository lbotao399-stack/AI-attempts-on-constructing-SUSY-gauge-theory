import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace D06R121Uniform

theorem sqrt_guard : (14:ℚ)^2<199 := by norm_num

theorem proj_upper : ((100:ℚ)/14 + 22/(7*(99/100)))/3 < 7/2 := by norm_num

theorem log_guard : (12053:ℚ)/10000 <
    1+187/1000+(187/1000)^2/2+(187/1000)^3/6 := by norm_num

theorem quadratic_guard : ((12053:ℚ)/10000-1)/(99/100)^2 < 22/100 := by norm_num

theorem uniform_far : (199/200:ℚ)*(99/100)*(43/100)-(187/1000)*(9/40)>3/8 := by norm_num

theorem uniform_endpoint :
    (199/200:ℚ)*(99/100)*(43/100)-(187/1000)*(9/40) >
      (2*(101/100)^3+1/500)*(43/100)^2 := by norm_num

theorem uniform_gaussian :
    (199/200:ℚ)^2/(4*(22/100)*(9/40)) > (2*(101/100)^3+1/500) := by norm_num

theorem uniform_switch :
    let r := (2*(22/100:ℚ)*(9/40)*(99/100))/(199/200)
    0<r ∧ r<43/100 ∧
      (199/200)*(99/100)*r-(187/1000)*(9/40) >
        (2*(101/100)^3+1/500)*r^2 := by norm_num

#print axioms sqrt_guard
#print axioms proj_upper
#print axioms log_guard
#print axioms quadratic_guard
#print axioms uniform_far
#print axioms uniform_endpoint
#print axioms uniform_gaussian
#print axioms uniform_switch
end D06R121Uniform
