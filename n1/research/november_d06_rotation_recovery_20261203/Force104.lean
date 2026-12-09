import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Finite algebra only: the two-moment radius rule, orbit moments, and weak-staple price. -/
namespace D06Force104

theorem radiusMoments {R : Type*} [Field R] (u v : R) (hu : u ≠ 0) (hv : v ≠ 0) :
    (u^2/v)*(v/u) = u ∧ (u^2/v)*(v/u)^2 = v := by
  constructor <;> field_simp

theorem radiusQuad {R : Type*} [Field R] (u v A B C : R) (hu : u ≠ 0) (hv : v ≠ 0) :
    (1-u^2/v)*A + (u^2/v)*(A+B*(v/u)+C*(v/u)^2) = A+B*u+C*v := by
  field_simp
  ring

theorem designMoments :
    (6:ℚ)*(1/15)+8*(3/40)=1 ∧
    (2:ℚ)*(1/15)+8*(3/40)*(1/3)=1/3 ∧
    (2:ℚ)*(1/15)+8*(3/40)*(1/9)=1/5 ∧
    (8:ℚ)*(3/40)*(1/9)=1/15 := by norm_num

theorem transverseVariance {R : Type*} [Field R] [CharZero R] (u v : R) :
    4*(v/15+(u-v)/3) = (1-(1-4*u+16*v/5))/3 := by ring

theorem calendarPrice : (8:ℚ)-4*(15/16)*3 = -(13/4) ∧
    (10:ℚ)-4*(15/16)*3 = -(5/4) := by norm_num

#print axioms radiusMoments
#print axioms radiusQuad
#print axioms designMoments
#print axioms transverseVariance
#print axioms calendarPrice

end D06Force104
