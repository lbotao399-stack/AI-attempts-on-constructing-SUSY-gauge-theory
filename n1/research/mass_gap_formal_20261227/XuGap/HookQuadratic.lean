import XuGap.HookTrace

/-!
# The future part of the step

V = a x²/6 has constant Hessian. Raising the first index gives
w = a, with unit coefficient in four spacetime dimensions.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

def hookGrad : TestDerivatives HookFn := ⟨hookD,hookD_swap⟩

def hookX (i : HookIdx) : HookFn :=
  ⟨fun x => x i, (EuclideanSpace.proj i : Momentum →L[ℝ] ℝ).contDiff (n := ∞)⟩

def hookQuad : HookFn :=
  (1/6 : ℝ) • ∑ i : HookIdx, hookSign i • (hookX i * hookX i)

theorem hookD_X (i j : HookIdx) :
    hookD i (hookX j) = if i = j then 1 else 0 := by
  ext x
  change fderiv ℝ (EuclideanSpace.proj j : Momentum →L[ℝ] ℝ) x (hookUnit i) = _
  rw [ContinuousLinearMap.fderiv]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    change hookUnit i i = 1
    simp [hookUnit,EuclideanSpace.single_apply]
  rw [if_neg h]
  change hookUnit i j = 0
  simp [hookUnit,EuclideanSpace.single_apply,h,Ne.symm h]

set_option synthInstance.maxHeartbeats 90000 in
theorem hookD_quad (i : HookIdx) :
    hookD i hookQuad = (1/3 : ℝ) • hookSign i • hookX i := by
  rw [hookQuad,map_smul,map_sum,Finset.sum_eq_single i]
  · rw [map_smul,hookD_mul,hookD_X,if_pos rfl,one_mul,mul_one]
    module
  · intro j _ h
    rw [map_smul,hookD_mul,hookD_X,if_neg (Ne.symm h),zero_mul,mul_zero,add_zero,smul_zero]
  · simp

set_option synthInstance.maxHeartbeats 90000 in
theorem hookD_hessian (i j : HookIdx) :
    hookD i (hookD j hookQuad) = (1/3 : ℝ) • hookMetric i j • (1 : HookFn) := by
  rw [hookD_quad,map_smul,map_smul,hookD_X]
  by_cases h : i = j <;> simp [h,hookMetric]

def flatPotential (a : HookIdx → ℝ) (i : HookIdx) : HookFn := a i • hookQuad

theorem flat_slope (a : HookIdx → ℝ) (i j k : HookIdx) :
    hookGrad.d k (hookGrad.curl (flatPotential a) i j) =
    (1/3 : ℝ) • (hookMetric i k • a j • (1 : HookFn) -
      hookMetric j k • a i • (1 : HookFn)) := by
  simp only [hookGrad,TestDerivatives.curl,flatPotential,map_sub,map_smul,hookD_hessian]
  rw [hookMetric_comm k i,hookMetric_comm k j]
  module

theorem flat_w (a : HookIdx → ℝ) (j : HookIdx) :
    hookGrad.w (flatPotential a) j = a j • (1 : HookFn) := by
  simp only [TestDerivatives.w,flat_slope,smul_comm (hookSign _) (1/3 : ℝ),
    smul_sub (hookSign _)]
  have h := metric_collapse j (fun i => a i • (1 : HookFn))
  simp_rw [hookMetric_comm _ j] at h
  rw [← Finset.smul_sum,Finset.sum_sub_distrib,metric_dimension,h]
  module

theorem flat_C (a : HookIdx → ℝ) (i j k : HookIdx) :
    hookGrad.C (flatPotential a) i j k = 0 := by
  rw [TestDerivatives.C,flat_slope,flat_w,flat_w]
  module

#print axioms XuGap.hookD_X
#print axioms XuGap.hookD_quad
#print axioms XuGap.hookD_hessian
#print axioms XuGap.flat_slope
#print axioms XuGap.flat_w
#print axioms XuGap.flat_C

end XuGap
