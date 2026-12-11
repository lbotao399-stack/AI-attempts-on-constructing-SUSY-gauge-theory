import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace D06WardLeakage138

theorem site_haar_square (β tang rad b coshHalf tie : ℝ) (hβ : β ≠ 0) :
    tang/(4*β) + (3/16)*coshHalf*b =
    (β/16)*((rad+(4/β^2)*tang) -
       (rad-2*(3/(2*β))*coshHalf*b+(3/(2*β))^2*tie) +
        (3/(2*β))^2*tie) := by
  field_simp
  ring

theorem thermal_pair_amgm (x y X Y : ℝ) (hyp : 0 ≤ (x-y)*(X-Y)) :
    X*y+Y*x ≤ X*x+Y*y := by linarith only [hyp]

theorem radial_residual (z w r a b c : ℝ) :
    (z-w)^2+(r*a)^2+(r*b)^2+(r*c)^2 =
    (z-w)^2+r^2*(a^2+b^2+c^2) := by ring

#print axioms site_haar_square
#print axioms thermal_pair_amgm
#print axioms radial_residual
end D06WardLeakage138
