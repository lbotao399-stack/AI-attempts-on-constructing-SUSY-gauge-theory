import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Exp

namespace QiuAngularAudit

theorem green_gap (a b t : ℝ) :
    (a+b*t^2)*(a*t^2+b)-t^2*(a+b)^2 = a*b*(1-t^2)^2 := by ring

theorem green_strict (a b t : ℝ) (ha : 0<a) (hb : 0<b)
    (ht : 0<t) (ht1 : t<1) :
    t^2*(a+b)^2 < (a+b*t^2)*(a*t^2+b) := by
  have hp : 0 < 1-t^2 := by nlinarith [mul_pos ht (sub_pos.mpr ht1)]
  have h := green_gap a b t
  have hpos : 0 < a*b*(1-t^2)^2 := by positivity
  linarith

theorem reflected_vector_negative (d o : ℝ) (h : d<o) :
    d+d-o-o<0 := by linarith

theorem reflected_minor_negative (d o : ℝ) (hd : 0≤d) (h : d<o) :
    d^2-o^2<0 := by
  have hp : 0 < (o-d)*(o+d) := mul_pos (sub_pos.mpr h) (by linarith)
  nlinarith

theorem axial_residue (u m : ℝ) :
    (-(u+m))^2+u^2=2*u^2+2*m*u+m^2 := by ring

theorem diagonal_residue (u m : ℝ) :
    (-(u+m))^2/2+3*(-(u+m))*u+u^2/2 = -2*u^2-2*m*u+m^2/2 := by ring

theorem residue_signs (u m : ℝ) (hu : 0<u) (hm : 0≤m) (h : m≤u) :
    0 < 2*u^2+2*m*u+m^2 ∧ -2*u^2-2*m*u+m^2/2 < 0 := by
  have hu2 : 0<u^2 := by positivity
  have hmu : 0≤m*u := mul_nonneg hm hu.le
  have hle : m^2≤u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hm hu.le)]
  constructor <;> nlinarith [sq_nonneg m]

theorem second_difference (b h : ℝ) (hb : 0<b) (hh : 0<h) (hbh : h<b) :
    1/(b+h)+1/(b-h)-2/b = 2*h^2/(b*(b^2-h^2)) := by
  have hp : 0 < b+h := by linarith
  have hm : 0 < b-h := by linarith
  have hq : 0 < b^2-h^2 := by nlinarith [mul_pos hm hp]
  field_simp [ne_of_gt hb,ne_of_gt hp,ne_of_gt hm,ne_of_gt hq]; ring

#print axioms green_gap
#print axioms green_strict
#print axioms reflected_vector_negative
#print axioms reflected_minor_negative
#print axioms axial_residue
#print axioms diagonal_residue
#print axioms residue_signs
#print axioms second_difference
end QiuAngularAudit
