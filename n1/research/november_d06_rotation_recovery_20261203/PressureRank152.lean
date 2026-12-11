import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Finite determinant identity and covariance-minor algebra only. -/
namespace D06PressureRank152

theorem area_difference (x1 x2 x3 y1 y2 y3 : ℚ) :
    x2*y3-x3*y2-x1*y3+x3*y1+x1*y2-x2*y1 =
    (x2-x1)*(y3-y1)-(x3-x1)*(y2-y1) := by ring

theorem centered_schur (u v ex ey xy : ℚ) :
    u*v-xy^2-ex*(ex*v-ey*xy)+ey*(ex*xy-ey*u) =
    (u-ex^2)*(v-ey^2)-(xy-ex*ey)^2 := by ring

theorem e2_covariance_three (a b c d e f : ℚ) :
    (a*b-d^2)+(a*c-e^2)+(b*c-f^2) =
      ((a+b+c)^2-(a^2+b^2+c^2+2*d^2+2*e^2+2*f^2))/2 := by ring

theorem runner_up_square (l1 l2 E : ℚ) (hle : l2≤l1) (h0 : 0≤l2)
  (hE : l1*l2≤E) : l2^2≤E := by nlinarith [mul_nonneg (sub_nonneg.mpr hle) h0]

#print axioms area_difference
#print axioms centered_schur
#print axioms e2_covariance_three
#print axioms runner_up_square
end D06PressureRank152
