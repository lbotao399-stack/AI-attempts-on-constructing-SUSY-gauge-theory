import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false
namespace CleanHessian

theorem commutator_axis_gap :
    (4*(377856-82944):ℝ)/390625 > 3 := by norm_num

theorem loop_poincare (M U E : ℝ) (hM : 0 < M)
    (h : U ≤ 240*M^2*E) :
    (1/(480*M^2))*U ≤ E/2 := by
  have hp : 0 < M^2 := sq_pos_of_pos hM
  have hp' : 0 < 480*M^2 := by positivity
  rw [div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ hp').2
  nlinarith only [h]

theorem wilson_opposite_amplitude (c s f : ℝ) (h : c^2+s^2=1) :
    8*s^2*(c^2-s^2)*f^2-16*s^2*c^2*f^2 = -8*s^2*f^2 := by
  calc
    8*s^2*(c^2-s^2)*f^2-16*s^2*c^2*f^2
      = -8*s^2*f^2*(c^2+s^2) := by ring
    _ = _ := by rw [h]; ring

theorem covariant_gap_combine (w p e a b c t : ℝ)
    (hw : a*e ≤ w) (hw' : b*p-c*e ≤ w)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ((1-t)*a-t*c)*e+t*b*p ≤ w := by
  have h1 := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr ht')
  have h2 := mul_le_mul_of_nonneg_left hw' ht
  nlinarith only [h1,h2]

theorem negative_rayleigh (w p h e : ℝ)
    (hw : w ≤ -4*e) (hp : |p| ≤ e) (hh : h ≤ e) :
    w+p+h ≤ -2*e := by
  have hp' : p ≤ e := le_trans (le_abs_self p) hp
  linarith

#print axioms commutator_axis_gap
#print axioms loop_poincare
#print axioms wilson_opposite_amplitude
#print axioms covariant_gap_combine
#print axioms negative_rayleigh
end CleanHessian
