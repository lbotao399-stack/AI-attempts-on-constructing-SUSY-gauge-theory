import XuGap.HookTails
import XuGap.HookSupport

/-!
# Which tests have compact time support
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

def hookResidual (R : ℝ) (a : HookIdx → ℝ) (j : HookIdx) : HookFn :=
  hookGrad.w (hookPotential R a) j - a j • hookTheta R

variable {R : ℝ} (hr : 0 < R) (a : HookIdx → ℝ)

include hr in
theorem hook_strip_C (i j k : HookIdx) :
    InStrip R (hookGrad.C (hookPotential R a) i j k) :=
  fun _ hx => hook_tail_C hr hx a i j k

include hr in
theorem hook_strip_residual (j : HookIdx) : InStrip R (hookResidual R a j) := by
  intro x hx
  change hookAtPoint x (hookGrad.w (hookPotential R a) j) - a j * hookStep R (timePart x) = 0
  rw [hook_tail_w hr hx,flat_w,map_smul,map_one,smul_eq_mul,smul_eq_mul,
    mul_one,mul_comm,sub_self]

include hr in
theorem hook_strip_theta (i : HookIdx) : InStrip R (hookD i (hookTheta R)) := by
  intro x hx
  rw [hookD_theta,(hookStep_const hr hx).deriv_eq,deriv_const',ite_self]

include hr in
theorem hook_strip_w (i j : HookIdx) :
    InStrip R (hookD i (hookGrad.w (hookPotential R a) j)) := by
  intro x hx
  have h := (hook_strip_residual hr a j).diff i x hx
  rw [hookResidual,map_sub,map_smul] at h
  change (hookD i (hookGrad.w (hookPotential R a) j)).val x -
    a j * (hookD i (hookTheta R)).val x = 0 at h
  rw [hook_strip_theta hr i x hx,mul_zero,sub_zero] at h
  exact h

include hr in
theorem hook_strip_dw (i j : HookIdx) :
    InStrip R (hookGrad.curl (hookGrad.w (hookPotential R a)) i j) := by
  intro x hx
  change (hookD i (hookGrad.w (hookPotential R a) j)).val x -
    (hookD j (hookGrad.w (hookPotential R a) i)).val x = 0
  rw [hook_strip_w hr a i j x hx,hook_strip_w hr a j i x hx,sub_zero]

#print axioms XuGap.hook_strip_C
#print axioms XuGap.hook_strip_residual
#print axioms XuGap.hook_strip_theta
#print axioms XuGap.hook_strip_w
#print axioms XuGap.hook_strip_dw

end XuGap
