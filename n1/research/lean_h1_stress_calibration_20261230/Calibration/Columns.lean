import Calibration.Tensor

/-! Scaling of the stress part and the affine dependence of the vacuum commutator error. The momentum term is kept fixed. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.Calibration

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 130000

open XuGap.VacuumStress
open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}

theorem chart_scale (C : MultipletChart Z F) (l : ℝ) (j k : HookIdx) (g : HookFn) :
    C.stressTwo (fzStress F l⁻¹) j k g = l • C.stressTwo (fzStress F 1) j k g := by
  rw [MultipletChart.stressTwo,upper_scale,map_smul,LinearMap.smul_apply,Complex.coe_smul]
  rfl

theorem chart_zero (C : MultipletChart Z F) (j k : HookIdx) (g : HookFn) :
    C.stressTwo (fzStress F 0) j k g = 0 := by
  simpa using chart_scale C 0 j k g

theorem wall_affine (C : MultipletChart Z F) (l : ℝ) (j : HookIdx) (t : ℝ) :
    wallError C (fzStress F l⁻¹) j t =
      l • (wallError C (fzStress F 1) j t - wallError C (fzStress F 0) j t) +
      wallError C (fzStress F 0) j t := by
  unfold wallError
  rw [chart_scale,chart_zero,zero_sub,sub_neg_eq_add,sub_add_cancel,sub_eq_add_neg]

theorem column_affine (C : MultipletChart Z F) (l : ℝ) (a : ι) (g : SpaceTest)
    (j : HookIdx) (t : ℝ) :
    columnError C (fzStress F l⁻¹) a g j t =
      l • (columnError C (fzStress F 1) a g j t - columnError C (fzStress F 0) a g j t) +
      columnError C (fzStress F 0) a g j t := by
  unfold columnError
  rw [wall_affine,map_add,map_smul,map_sub,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.sub_apply]
  rfl

theorem sample_affine (C : MultipletChart Z F) (l : ℝ) (a : ι) (j : HookIdx)
    (x : Momentum) (n : ℕ) :
    sample C (fzStress F l⁻¹) a j x n =
      l • (sample C (fzStress F 1) a j x n - sample C (fzStress F 0) a j x n) +
      sample C (fzStress F 0) a j x n :=
  column_affine C l a _ j _

#print axioms XuGap.Calibration.chart_scale
#print axioms XuGap.Calibration.chart_zero
#print axioms XuGap.Calibration.wall_affine
#print axioms XuGap.Calibration.column_affine
#print axioms XuGap.Calibration.sample_affine

end XuGap.Calibration
