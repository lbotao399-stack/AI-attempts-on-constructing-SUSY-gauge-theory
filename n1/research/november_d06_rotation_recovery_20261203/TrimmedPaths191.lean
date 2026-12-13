import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace D06.R191

/-- The Dirichlet-path identity on three actual interacting slots. -/
theorem dirichlet_three (x y z : ℚ) :
    2*(x^2+y^2+z^2)-2*(x*y+y*z) =
    x^2+(y-x)^2+(z-y)^2+z^2 := by ring

theorem finite_path_subtraction (g beta c : ℚ) (hg : 0 ≤ g)
    (hc : c ≤ 1/4) (hb : 0 ≤ beta) :
    (1-c)*beta*g ≥ (3/4)*beta*g := by
  have h := mul_nonneg (mul_nonneg (show 0 ≤ 1/4-c by linarith) hb) hg
  linarith only [h, show
    (1-c)*beta*g-(3/4)*beta*g=(1/4-c)*beta*g by ring]

/-- Relative frequency loss expressed without a square root (z is λ'/λ). -/
theorem relative_frequency (z eps : ℚ) (hz : 0 ≤ z)
    (h1 : z^2 = 1-eps) (h2 : z ≤ 1) :
    1-z ≤ eps := by
  have h := mul_nonneg hz (show 0 ≤ 1-z by linarith)
  nlinarith only [h,h1]

theorem power_square_guard (s : ℚ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (1-s)^2 ≤ 1-s := by
  have h := mul_nonneg h0 (show 0 ≤ 1-s by linarith)
  linarith only [h, show (1-s)-(1-s)^2 = s*(1-s) by ring]

theorem timeline_ledger (rho : ℚ) (h : rho < 7/5) :
    0 < 11/10-rho/2-2/5 := by linarith

theorem iteration_boundary :
    (11/10:ℚ)-(7/5)/2-2/5 = 0 := by norm_num

#print axioms dirichlet_three
#print axioms finite_path_subtraction
#print axioms relative_frequency
#print axioms power_square_guard
#print axioms timeline_ledger
#print axioms iteration_boundary
end D06.R191
