import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06HodgeRetardation142
section BoundedRingCore
variable {R : Type*} [Ring R]

/-- The two ordered resolvent identities give a finite remainder; no power-series smallness. -/
theorem oneRetardedTerm (f s z : R) (hL : f = s - s*z*f) (hR : f = s - f*z*s) :
    f = s - s*z*s + s*z*f*z*s := by
  calc
    f = s-s*z*f := hL
    _ = s-s*z*(s-f*z*s) := congrArg (fun w : R => s-s*z*w) hR
    _ = _ := by noncomm_ring

/-- Two right/left block solves give the three nonconstant low-resolvent
pieces of the signed high insertion, plus the pure contact. -/
theorem correctionBlocks (vL uL k b c d v u : R) :
    -(vL*c - uL*k*b*c)*(c*v - c*d*k*u)
      = -(vL*c*c*v) + vL*c*c*d*k*u + uL*k*b*c*c*v
        - uL*k*b*c*c*d*k*u := by noncomm_ring

theorem exactRemainderDifference (f s z : R)
    (hL : f = s - s*z*f) (hR : f = s - f*z*s) :
    f-(s-s*z*s) = s*z*f*z*s := by
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm]
  exact oneRetardedTerm f s z hL hR

end BoundedRingCore

theorem retainedPrice (a A T U k : ℝ) (hT : T ≠ 0) (hk : k ≠ 0) :
    a^2*(A*T)^2*(U/(T^2*k^2)) = a^2*A^2*U/k^2 := by field_simp

theorem everyPricePower (e : ℚ) (he : 0<e) :
    8-6-2*(1+e) = -2*e ∧ -2*e<0 := by constructor <;> linarith

theorem selectedPricePower (eta e : ℚ) (he : 0<e) (hh : 0<eta) :
    8+15/16-2*(6+15/32+2*eta+e) = -4-4*eta-2*e ∧ -4-4*eta-2*e<0 := by
  constructor <;> linarith

theorem earlierSelectedMargin (eta e : ℚ) :
    (-6-15/32-2*eta)+(6+15/32+2*eta+e) = e := by ring

theorem earlierEveryMargin : (-2/3:ℚ) + 1/2 = -1/6 := by norm_num

#print axioms oneRetardedTerm
#print axioms correctionBlocks
#print axioms exactRemainderDifference
#print axioms retainedPrice
#print axioms everyPricePower
#print axioms selectedPricePower
#print axioms earlierSelectedMargin
#print axioms earlierEveryMargin
end D06HodgeRetardation142
