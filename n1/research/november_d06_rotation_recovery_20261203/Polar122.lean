import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace D06R122Polar
theorem polar_square_margin : (50/47:ℚ) < (104/100)^2 := by norm_num
theorem magnetic_ceiling : (1/2:ℚ)*51*16*(104/100)^2+64 < 510 := by norm_num
theorem new_tube_guard : (230:ℚ)^2*(223/100)*(3/400000000) < (3/100)^2 := by norm_num
theorem new_site_price : (510*(230:ℚ)^2+8*230)*(3/400000000) < 21/100 := by norm_num
theorem original_far_guard : (3/400000000:ℚ) < 1/2800 := by norm_num
theorem old_cap_increase : (3/400000000:ℚ) = (15/2)*(1/1000000000) := by norm_num
#print axioms polar_square_margin
#print axioms magnetic_ceiling
#print axioms new_tube_guard
#print axioms new_site_price
#print axioms original_far_guard
#print axioms old_cap_increase
end D06R122Polar
