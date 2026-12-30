import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
namespace Paper
noncomputable section
variable {n : ℕ}

def cutReflectionCoord (c x : ZMod n) : ZMod n := 2*c+1-x

/-- Exact AP seam is preserved under reversal of the reflected link. -/
theorem cutReflection_next_is_cut_iff (c x : ZMod n) :
    cutReflectionCoord c (x+1)=c ↔ x=c := by
  unfold cutReflectionCoord
  constructor
  · intro h
    linear_combination -h
  · intro h
    rw [h]
    ring

theorem cutReflection_involution (c x : ZMod n) :
    cutReflectionCoord c (cutReflectionCoord c x)=x := by
  unfold cutReflectionCoord
  ring

/-- On the integer lifts the actual odd-root embedding intertwines the coarse
and doubled-fine reflection with no displaced midpoint. -/
theorem odd_fine_reflection_lift (c x : ℤ) :
    2*(2*c+1-x)+1=4*c+4-(2*x+1) := by ring

theorem cutReflection_sign_preserved (c x : ZMod n) :
    (if cutReflectionCoord c (x+1)=c then (-1:ℤ) else 1) =
      (if x=c then (-1:ℤ) else 1) := by
  by_cases h : x=c <;> simp [cutReflection_next_is_cut_iff,h]

#print axioms cutReflection_next_is_cut_iff
#print axioms cutReflection_involution
#print axioms odd_fine_reflection_lift
#print axioms cutReflection_sign_preserved
end
end Paper
