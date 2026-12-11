import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Defs

/- Finite algebra only; integration by parts, the actual force and the
   analytic Poincare estimate are proved in the accompanying note. -/
namespace D06MaskGap154

theorem two_coordinate_signs (p di dj si sj : ℚ) :
  (-p*di-2*si)*(-p*dj-2*sj) =
  p^2*di*dj+2*p*(di*sj+dj*si)+4*si*sj := by ring

theorem diagonal_offdiagonal (whole diag : ℚ) : whole-diag+diag=whole := by ring

theorem weighted_mixed_sign (wi wj cross mixed : ℚ) :
  wi^2*(mixed^2-cross)+wj^2*(mixed^2-cross) =
  (wi^2+wj^2)*mixed^2-(wi^2+wj^2)*cross := by ring

theorem weighted_project (gap loss x y : ℚ)
    (hx : 0 < x) (h : (gap-loss)*x^2 ≤ x*y) :
    (gap-loss)*x ≤ y := by
  by_contra! hb
  have q := mul_pos (sub_pos.mpr hb) hx
  nlinarith only [h,q]

theorem eigenvalue_floor (gap eig : ℚ) (positive : 0<eig)
    (h : gap*eig ≤ eig^2) : gap ≤ eig := by
  by_contra! hb
  have q := mul_pos (sub_pos.mpr hb) positive
  nlinarith only [h,q]

theorem bad_staple_budget (defects traces mode : ℚ)
    (h : defects+traces=6) (ht : traces≤mode) (hs : mode≤3/8) :
    45/8 ≤ defects := by linarith

theorem exceptional_price :
    (15/16:ℚ)*(45/8)=675/128 ∧
    (4:ℚ)-4*(675/128) = -(547/32) ∧
    (7:ℚ)+4-547/32 = -(195/32) := by norm_num

#print axioms two_coordinate_signs
#print axioms diagonal_offdiagonal
#print axioms weighted_mixed_sign
#print axioms weighted_project
#print axioms eigenvalue_floor
#print axioms bad_staple_budget
#print axioms exceptional_price
end D06MaskGap154
