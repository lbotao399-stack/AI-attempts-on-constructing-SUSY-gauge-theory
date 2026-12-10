import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Finite guards only. No assertion of mechanization of the Wilson trace. -/
namespace D06R122JSharp
theorem young_real (x y : ℚ) :
    (x+y)^2 ≤ (51/50)*x^2 + 51*y^2 := by
  nlinarith [sq_nonneg (x-50*y)]

theorem incidence_guard :
    (1/2:ℚ)*51*16*3^2 + 64 < 3800 := by norm_num

theorem individual_guard :
    (1/2:ℚ)*(51/50)*4*(101/100)^2*(43/100) < 91/100 := by norm_num

theorem disk_guard : (230:ℚ)^2*(23/10)/10^9 < (3/250)^2 := by norm_num

theorem ratio_guard (a t : ℚ) (ha : 0 ≤ a) (ht : 0 < t) :
    0 ≤ (2*39*(11/4)*a)/(230*a+t) ∧
    (2*39*(11/4)*a)/(230*a+t) ≤ 47/50 := by
  have hd : 0 < 230*a+t := by linarith
  constructor
  · exact div_nonneg (by linarith) hd.le
  · apply (div_le_iff₀ hd).2; linarith

theorem square_split (a t : ℚ) :
    (230*a+t)^2 = 230^2*a^2+460*a*t+t^2 := by ring

theorem source_price_guard :
    (3800*230^2+8*230:ℚ)/10^9 < 21/100 := by norm_num

theorem shell_guard :
    (7/10:ℚ)/(1-1/4) < 1 := by norm_num

theorem tail_guard :
    (2:ℚ)*4*(22/25)*(107/250) > 3 ∧ (96:ℚ)/10^9 = 12/125000000 := by norm_num

#print axioms young_real
#print axioms incidence_guard
#print axioms individual_guard
#print axioms disk_guard
#print axioms ratio_guard
#print axioms square_split
#print axioms source_price_guard
#print axioms shell_guard
#print axioms tail_guard
end D06R122JSharp
