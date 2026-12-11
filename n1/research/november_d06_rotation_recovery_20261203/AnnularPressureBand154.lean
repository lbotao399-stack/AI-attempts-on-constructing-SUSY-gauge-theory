import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs
namespace D06AnnularPressureBand154
open scoped BigOperators
/-- Color-paste cost on actual finite vectors before expectation. -/
theorem color_paste {ι : Type*} (S : Finset ι) (v : ι → ℚ) :
    (∑ j ∈ S, v j)^2 ≤ (S.card : ℚ) * ∑ j ∈ S, (v j)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℚ)) v
/-- Exact rational calibration of the two radical/calendar examples. -/
theorem first_exponents :
    (-2+8*(1/5)+4*(1-11/10+1/5) : ℚ)=0 ∧
    (-2+8*(1/5)+1-1/5 : ℚ)=2/5 ∧
    (1/3-12/30 : ℚ) = -1/15 := by norm_num
theorem second_exponents :
    (-2+8*(1/6)+4*(1-1+1/6) : ℚ)=0 ∧
    (-2+8*(1/6)+1-1/6 : ℚ)=1/6 ∧
    (1/3-12/36 : ℚ)=0 := by norm_num
/-- Split the signed compact-range spectral quartic contrast. -/
theorem split_contrast (c r d s : ℚ) :
    (c-3*d)-(r-3*s)=(c-r)-3*(d-s) := by ring
#print axioms color_paste
#print axioms first_exponents
#print axioms second_exponents
#print axioms split_contrast
end D06AnnularPressureBand154
