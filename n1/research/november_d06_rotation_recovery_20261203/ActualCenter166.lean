import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Exact scalar checks; no diffusion, conditional probability, or continuum theorem. -/
namespace D06ActualCenter166

theorem sqrt_first_jet_scale (c : ℚ) :
    25 + 1 - 10*c = 16 + 10*(1-c) := by ring

theorem center_schur_rates :
    (6 : ℚ) * (10 / (2*4)) = 15/2 ∧
    (6 : ℚ) * (1 - 1/6) = 5 := by norm_num

theorem symmetric_length_product (x : ℚ) :
    (26 + 10*x) * (26 - 10*x) = 676 - 100*x^2 := by ring

theorem radius_separation (x : ℚ) (hx : (1 : ℚ)/4 ≤ x^2) :
    676 - 100*x^2 ≤ 651 := by linarith

theorem angular_component_rate (x : ℚ) (h : x^2 ≤ (1 : ℚ)/4) :
    (1 : ℚ)/4 ≤ (1-x^2)/3 := by linarith

#print axioms sqrt_first_jet_scale
#print axioms center_schur_rates
#print axioms symmetric_length_product
#print axioms radius_separation
#print axioms angular_component_rate
end D06ActualCenter166
