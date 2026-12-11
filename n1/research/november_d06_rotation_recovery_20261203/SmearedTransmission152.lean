import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Finite algebra only; no measure, Fourier smoothness or mixing theorem formalized. -/
namespace D06SmearedTransmission152

theorem threshold_unsaturated (u x y : ℚ) (h : x = u) (hy : 0≤y) : 2*x+2*y ≥ 2*u := by linarith

theorem threshold_saturated (u x y : ℚ) (h : y = u) (hx : 0≤x) : 2*x+2*y ≥ 2*u := by linarith

theorem pair_covariance_reassembly (x1 x2 y1 y2 a1 a2 b1 b2 : ℚ) :
    (a1*x1+a2*x2)*(b1*y1+b2*y2) =
      a1*b1*(x1*y1)+a1*b2*(x1*y2)+a2*b1*(x2*y1)+a2*b2*(x2*y2) := by ring

theorem independent_copy_polarization (x x' y y' : ℚ) :
    (x-x')*(y-y') = x*y+x'*y'-x*y'-x'*y := by ring

theorem normalized_profile_power : (-2:ℚ)*2+4=0 := by norm_num

theorem normalized_pair_count_power : (4:ℚ)-4=0 := by norm_num

theorem pointwise_shell_power : (4:ℚ)+4=8 := by norm_num

theorem smeared_shell_price (δ : ℚ) :
    (4:ℚ) + (-2-δ) = 2-δ ∧ 2-(2-δ)=δ := by constructor <;> ring

theorem strong_probability_price (q δ : ℚ) :
    q*(2+δ) = q*2+q*δ := by ring

#print axioms threshold_unsaturated
#print axioms threshold_saturated
#print axioms pair_covariance_reassembly
#print axioms independent_copy_polarization
#print axioms normalized_profile_power
#print axioms normalized_pair_count_power
#print axioms pointwise_shell_power
#print axioms smeared_shell_price
#print axioms strong_probability_price
end D06SmearedTransmission152
