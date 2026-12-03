import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace SignedScalarSpectralBracket

theorem reflected_real_imag_bracket (q lo hi : ℝ) (hr : q≤hi) (hi' : -q≤-lo) : lo≤q ∧ q≤hi := by
  constructor <;> linarith

theorem diagonal_contact_cancel (q lo hi d : ℝ) (hl : lo+d≤q+d) (hh : q+d≤hi+d) : lo≤q ∧ q≤hi := by
  constructor <;> linarith

theorem lattice_denominator (r c : ℝ) : 1-2*r*c+r^2=(1-r)^2+r*(2-2*c) := by ring

theorem stieltjes_monotone (s u v w : ℝ) (hs : 0<s) (hu : 0≤u) (huv : u≤v) (hw : 0≤w) :
    w/(s+v)≤w/(s+u) := by
  have h1 : 0<s+u := by linarith
  have h2 : 0<s+v := by linarith
  apply (div_le_div_iff₀ h2 h1).2
  exact mul_le_mul_of_nonneg_left (by linarith) hw

theorem contact_upper (K L K0 L0 b p err : ℝ) (h : K+L≤K0+L0) (hL : L0-L≤b*p^2+err) :
    K-(K0+b*p^2)≤err := by linarith

theorem contact_lower (K L Ks Ls L0 b p err : ℝ) (h : Ks+Ls≤K+L) (hL : b*p^2-err≤L0-L) :
    Ks+Ls-L0+b*p^2-err≤K := by linarith

theorem divided_difference (a b c s : ℝ) (hab : a<b) (hbc : b<c) (ha : 0<a) (hs : 0≤s) :
    ((1/(c+s)-1/(b+s))/(c-b)-(1/(b+s)-1/(a+s))/(b-a))/(c-a)
      = 1/((a+s)*(b+s)*(c+s)) := by
  have h1 : 0<a+s := by linarith
  have h2 : 0<b+s := by linarith
  have h3 : 0<c+s := by linarith
  have h4 : 0<b-a := by linarith
  have h5 : 0<c-b := by linarith
  have h6 : 0<c-a := by linarith
  field_simp [ne_of_gt h1,ne_of_gt h2,ne_of_gt h3,ne_of_gt h4,ne_of_gt h5,ne_of_gt h6]; ring

theorem divided_diff_weight (z s M : ℝ) (hz : z≤M) (hs : 0≤s) (hM : 1≤M) : z+s≤M*(1+s) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hM) hs]

theorem rebase_numerator (Z A u : ℝ) : (Z-A)^2=(A+u)^2-(Z+u)*(A+u)+(Z-A)*(Z+u) := by ring

theorem infinity_contact_positive (d Z : ℝ) (hd : 0≤d) : 0≤d*(Z-1)^2 := by positivity

#print axioms reflected_real_imag_bracket
#print axioms diagonal_contact_cancel
#print axioms lattice_denominator
#print axioms stieltjes_monotone
#print axioms contact_upper
#print axioms contact_lower
#print axioms divided_difference
#print axioms divided_diff_weight
#print axioms rebase_numerator
#print axioms infinity_contact_positive
end SignedScalarSpectralBracket
