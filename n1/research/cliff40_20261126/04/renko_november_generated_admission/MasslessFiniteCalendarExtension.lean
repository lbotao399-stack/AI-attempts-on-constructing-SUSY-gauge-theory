import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace MasslessFiniteCalendarExtension

theorem schur_residual_contraction (ny nw cross : ℝ)
    (hn : 0 ≤ nw) (hc : nw ≤ cross) :
    ny-2*cross+nw ≤ ny := by linarith

theorem recursive_error_weight (w W a b j : ℝ) :
    w*(W*(a+j*b)+W*b) = (w*W)*(a+(j+1)*b) := by ring

theorem fixed_determinant_ratio (c0 c0' ci ci' b : ℝ)
    (hb : b ≠ 0) (h1 : ci*b = -c0) (h2 : ci'*b = -c0)
    (h3 : ci*b = -c0') : ci=ci' ∧ c0=c0' := by
  constructor
  · apply mul_right_cancel₀ hb
    linarith
  · linarith

theorem neg_det_positive_scale (d : ℝ) (hd : d < 0) (h : d^2 = (-d)^3) :
    d = -1 := by
  have h0 : d ≠ 0 := ne_of_lt hd
  have hsq : d*d ≠ 0 := mul_ne_zero h0 h0
  have hh : d*d*(-d-1)=0 := by nlinarith
  exact by
    have := (mul_eq_zero.mp hh).resolve_left hsq
    linarith

theorem level_weight (a2 B2 R3 L : ℝ) (h : a2*B2=R3) (hL : L ≠ 0) :
    (a2/L^5)*(B2*L^8)=R3*L^3 := by
  field_simp
  exact h

#print axioms schur_residual_contraction
#print axioms recursive_error_weight
#print axioms fixed_determinant_ratio
#print axioms neg_det_positive_scale
#print axioms level_weight
end MasslessFiniteCalendarExtension