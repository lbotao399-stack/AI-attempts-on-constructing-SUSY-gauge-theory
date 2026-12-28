import XuGap.HookStep
import XuGap.HookQuadratic

/-!
# The germ of the potential at times outside the transition

Although the potential grows quadratically, C, the derivative of w
and the difference between w and the ordinary test all vanish here.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

def hookPotential (R : ℝ) (a : HookIdx → ℝ) (i : HookIdx) : HookFn :=
  hookTheta R * flatPotential a i

def hookAtPoint (x : Momentum) : HookFn →ₐ[ℝ] ℝ where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl
  commutes' _ := rfl

variable {R : ℝ} {x : Momentum} (hr : 0 < R) (ht : R < |timePart x|) (a : HookIdx → ℝ)

include hr ht in
theorem hook_tail_second (i j k : HookIdx) :
    hookAtPoint x (hookGrad.d k (hookGrad.d j (hookPotential R a i))) =
    hookStep R (timePart x) • hookAtPoint x (hookGrad.d k (hookGrad.d j (flatPotential a i))) := by
  let c := hookStep R (timePart x)
  have he : (hookPotential R a i).val =ᶠ[𝓝 x] (c • flatPotential a i).val := by
    filter_upwards [(hookStep_const hr ht).comp_tendsto timePart.continuous.continuousAt] with y hy
    exact congrArg (fun u => u * (flatPotential a i).val y) hy
  have hd := (hookD_local k (hookD_local j he)).eq_of_nhds
  change hookAtPoint x (hookGrad.d k (hookGrad.d j (hookPotential R a i))) =
    hookAtPoint x (hookGrad.d k (hookGrad.d j (c • flatPotential a i))) at hd
  rw [hd,map_smul,map_smul,map_smul]

include hr ht in
theorem hook_tail_slope (i j k : HookIdx) :
    hookAtPoint x (hookGrad.d k (hookGrad.curl (hookPotential R a) i j)) =
    hookStep R (timePart x) • hookAtPoint x (hookGrad.d k (hookGrad.curl (flatPotential a) i j)) := by
  simp only [TestDerivatives.curl,map_sub,hook_tail_second hr ht,smul_sub]

include hr ht in
theorem hook_tail_w (j : HookIdx) :
    hookAtPoint x (hookGrad.w (hookPotential R a) j) =
    hookStep R (timePart x) • hookAtPoint x (hookGrad.w (flatPotential a) j) := by
  simp only [TestDerivatives.w,map_sum,map_smul,hook_tail_slope hr ht,Finset.smul_sum,
    smul_comm (hookSign _) (hookStep R _)]

include hr ht in
theorem hook_tail_C (i j k : HookIdx) :
    hookAtPoint x (hookGrad.C (hookPotential R a) i j k) = 0 := by
  have h : hookAtPoint x (hookGrad.C (hookPotential R a) i j k) =
      hookStep R (timePart x) • hookAtPoint x (hookGrad.C (flatPotential a) i j k) := by
    simp only [TestDerivatives.C,map_smul,map_add,map_sub,hook_tail_slope hr ht,hook_tail_w hr ht]
    module
  rw [h,flat_C,map_zero,smul_zero]

#print axioms XuGap.hook_tail_second
#print axioms XuGap.hook_tail_slope
#print axioms XuGap.hook_tail_w
#print axioms XuGap.hook_tail_C

end XuGap
