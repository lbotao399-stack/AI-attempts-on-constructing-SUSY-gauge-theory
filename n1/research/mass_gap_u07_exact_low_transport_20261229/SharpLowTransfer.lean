import XuGap.SharpLowSplit
import XuGap.SharpLowInverse

/-!
# One map fixing the recorded rows and reproducing the buffered low input

The unknown vector w is determined by P w = P v and a contractive
correction for the remaining part. No inverse of a restricted output
matrix occurs.
-/

noncomputable section
open LinearMap
namespace XuGap.SharpLow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) (P F : E →ₗ[ℂ] E)

def correction := (hidden P).comp F

theorem correction_apply (x : E) : correction P F x = hidden P (F x) := rfl

variable [FiniteDimensional ℂ E]

def recover : E →ₗ[ℂ] E := (solve hc hc' (correction P F)).comp P

theorem recover_iff (v w : E) : recover hc hc' P F v = w ↔
    w - clamp c (correction P F) w = P v :=
  solve_iff hc hc' _ _ _

theorem recover_equation (v : E) :
    recover hc hc' P F v - clamp c (correction P F) (recover hc hc' P F v) = P v :=
  solve_equation hc hc' _ _

theorem recover_zero (v : E) (hv : P v = 0) : recover hc hc' P F v = 0 := by
  rw [recover,comp_apply,hv,map_zero]

theorem reproduce (hb : ∀ x, ‖hidden P (F x)‖^2 ≤ c^2 * ‖x‖^2)
    (x : E) (hx : F x = x) : recover hc hc' P F x = x := by
  rw [recover_iff,clamp_eq_sq (correction P F) hc hb,correction_apply,hx,hidden_apply,
    sub_sub_cancel]

variable {P} (hp : Orthogonal P)
include hp

theorem preserve (v : E) : P (recover hc hc' P F v) = P v := by
  have h := congrArg P (recover_equation hc hc' P F v)
  rwa [map_sub,clamp,LinearMap.smul_apply,map_smul,correction_apply,hp.kill,
    smul_zero,sub_zero,hp.twice] at h

theorem same_input (v : E) : recover hc hc' P F (P v) = recover hc hc' P F v := by
  rw [recover,comp_apply,comp_apply,hp.twice]

theorem same_kernel (v : E) : recover hc hc' P F v = 0 ↔ P v = 0 := by
  refine ⟨fun h => ?_,recover_zero hc hc' P F v⟩
  rw [← preserve hc hc' F hp v,h,map_zero]

theorem again (v : E) :
    recover hc hc' P F (recover hc hc' P F v) = recover hc hc' P F v := by
  rw [← same_input hc hc' F hp, preserve hc hc' F hp, same_input hc hc' F hp]

#print axioms XuGap.SharpLow.correction
#print axioms XuGap.SharpLow.correction_apply
#print axioms XuGap.SharpLow.recover
#print axioms XuGap.SharpLow.recover_iff
#print axioms XuGap.SharpLow.recover_equation
#print axioms XuGap.SharpLow.recover_zero
#print axioms XuGap.SharpLow.reproduce
#print axioms XuGap.SharpLow.preserve
#print axioms XuGap.SharpLow.same_input
#print axioms XuGap.SharpLow.same_kernel
#print axioms XuGap.SharpLow.again

end XuGap.SharpLow
