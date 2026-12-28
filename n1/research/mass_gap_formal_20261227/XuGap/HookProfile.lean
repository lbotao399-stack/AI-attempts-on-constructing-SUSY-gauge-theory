import XuGap.HookStrip

/-!
# One fixed smooth profile, tested at x/R

The global minus sign and the three metric factors belong to the
contraction with the distribution, leaving lower indices on C here.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

def hookTest (R : ℝ) (a : HookIdx → ℝ) (i j k : HookIdx) : HookFn :=
  hookChi R * hookGrad.C (hookPotential R a) i j k

theorem IsHook.apply {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {u : HookIdx → HookIdx → HookIdx → M}
    (h : IsHook u) (L : M →ₗ[ℝ] N) : IsHook (fun i j k => L (u i j k)) := by
  refine ⟨fun i j k => (congrArg L (h.1 i j k)).trans (map_neg L _),?_,?_⟩
  · intro i j k
    rw [← map_add,← map_add,h.2.1,map_zero]
  · intro j
    simp_rw [← map_smul,← map_sum,h.2.2,map_zero]

theorem hookTest_shape (R : ℝ) (a : HookIdx → ℝ) : IsHook (hookTest R a) :=
  (hookGrad.hook (hookPotential R a)).apply (Algebra.lmul ℝ HookFn (hookChi R))

theorem hookTest_compact {R : ℝ} (hr : 0 < R) (a : HookIdx → ℝ) (i j k : HookIdx) :
    HasCompactSupport (hookTest R a i j k).val :=
  hookChi_compact hr (hook_strip_C hr a i j k)

theorem hookQuad_scale (R : ℝ) : hookScale R hookQuad = (R⁻¹)^2 • hookQuad := by
  have h (i : HookIdx) : hookScale R (hookX i) = R⁻¹ • hookX i := rfl
  ext x
  change hookAtPoint x (hookScale R hookQuad) = hookAtPoint x ((R⁻¹)^2 • hookQuad)
  simp only [hookQuad,map_smul,map_sum,map_mul,h,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem hookPotential_scale {R : ℝ} (hr : 0 < R) (a : HookIdx → ℝ) :
    hookPotential R a = fun i => R^2 • hookScale R (hookPotential 1 a i) := by
  have ht : hookScale R (hookTheta 1) = hookTheta R := by
    ext x
    change hookStep 1 (timePart (R⁻¹ • x)) = hookStep R (timePart x)
    simp [hookStep]
  funext i
  ext x
  change hookAtPoint x (hookPotential R a i) = hookAtPoint x (R^2 • hookScale R (hookPotential 1 a i))
  simp only [hookPotential,flatPotential,map_mul,map_smul,ht,hookQuad_scale,smul_eq_mul]
  field_simp

theorem hookTest_scale {R : ℝ} (hr : 0 < R) (a : HookIdx → ℝ) (i j k : HookIdx) :
    hookTest R a i j k = hookScale R (hookTest 1 a i j k) := by
  have hc : hookScale R (hookChi 1) = hookChi R := by
    ext x
    change (hookChi 1).val (R⁻¹ • x) = (hookChi R).val x
    simp [hookChi_apply]
  have e := hookGrad.pull_C (hookPotential 1 a) (hookScale R).toLinearMap hr (hookD_scale R) i j k
  rw [hookTest,hookTest,hookPotential_scale hr,map_mul,hc]
  exact congrArg (hookChi R * ·) e

theorem hookTest_profile {R : ℝ} (hr : 0 < R) (a : HookIdx → ℝ) (i j k : HookIdx)
    (x : Momentum) : (hookTest R a i j k).val x = (hookTest 1 a i j k).val (R⁻¹ • x) := by
  rw [hookTest_scale hr]
  rfl

#print axioms XuGap.IsHook.apply
#print axioms XuGap.hookTest_shape
#print axioms XuGap.hookTest_compact
#print axioms XuGap.hookQuad_scale
#print axioms XuGap.hookPotential_scale
#print axioms XuGap.hookTest_scale
#print axioms XuGap.hookTest_profile

end XuGap
