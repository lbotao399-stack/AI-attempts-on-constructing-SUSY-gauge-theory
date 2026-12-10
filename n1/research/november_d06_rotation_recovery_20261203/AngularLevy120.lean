import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Real.Sqrt

/-! Finite exact algebra from the true log angular generator.
The actual DtN PDE, limiting measure and analytic estimates are separate. -/
namespace D06R120AngularLevy

theorem radial_jacobian_sq (u c : ℝ) (h : c=1-u^2/4) :
    u^2*c = u^2-u^4/4 := by rw [h]; ring

theorem chord_fundamental (t : ℝ) : 2*(1-t) = 2-2*t := by ring

theorem paired_commutator {A : Type*} [Ring A] (R S P Q : A) :
    2*((R+S)-(P*R+Q*S)) =
    (2-(P+Q))*(R+S)-(P-Q)*(R-S) := by
  noncomm_ring

theorem saddle_relation (p w : ℝ) (h : w^2=1+p^2) :
    1-(w-p)^2 = 2*p*(w-p) := by nlinarith

theorem saddle_product (p w : ℝ) (h : w^2=1+p^2) :
    (w-p)*(w+p)=1 := by nlinarith

theorem coefficients_ratio (q : ℝ) :
    3*(1-q^2)+q^2=3-2*q^2 := by ring

theorem large_q_margin91 : (2*(3-2*(91/100:ℝ)^2))^2 <
    38^2*(1-(91/100:ℝ)^2)^3 := by norm_num

theorem large_q_margin95 : (2*(3-2*(95/100:ℝ)^2))^2 <
    80^2*(1-(95/100:ℝ)^2)^3 := by norm_num

theorem physical_cut_margin : (2:ℝ)*4*(99/100)*(40/100)>3 := by norm_num

theorem joint_far_margin : (2:ℝ)*4*(95/100)*(43/100)>3 := by norm_num

theorem quadratic_bound (u : ℝ) (h0 : 0≤u) (h : u≤43/100) :
    2*(101/100:ℝ)^2*u^2 ≤ (88/100)*u := by
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h)]

#print axioms radial_jacobian_sq
#print axioms chord_fundamental
#print axioms paired_commutator
#print axioms saddle_relation
#print axioms saddle_product
#print axioms coefficients_ratio
#print axioms large_q_margin91
#print axioms large_q_margin95
#print axioms physical_cut_margin
#print axioms joint_far_margin
#print axioms quadratic_bound

end D06R120AngularLevy
