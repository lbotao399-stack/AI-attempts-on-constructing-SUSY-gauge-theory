import D4Bridge.DualDerivative
import D4Bridge.AxialThree

/-! Transfer the derivative of the two-form to a compact test. The
outer negative sign is exactly the one in dualDivergence. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable (C : MultipletChart Z F)

theorem signed_eval {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    [Module ℝ Y] [IsScalarTower ℝ ℂ Y] (a b c d : ℝ) (v : Y) :
    a • ((b:ℂ) • (c:ℂ) • (d:ℂ) • -v) = -((a*b*c*d) • v) := by
  simp only [Cartesian.real_scale,smul_neg,smul_smul,← mul_assoc]

set_option synthInstance.maxHeartbeats 90000 in
theorem axial_volume (i j : Fin 4) (g : HookFn) (hg : HasCompactSupport g.val) :
    (hookSign i * hookSign j) • chartDensity C (DualTensor.volume
      (DualTensor.raised F) i j) g = dualDivergence (axialForm C) i j g := by
  rw [← chart_apply C _ g hg]
  simp only [DualTensor.volume,DualTensor.raised,map_sum,map_smul,partial_chart,
    dualDivergence,LinearMap.neg_apply,LinearMap.sum_apply,
    LinearMap.comp_apply,axialForm,LinearMap.smul_apply,Finset.smul_sum]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ => ?_
  exact signed_eval (hookSign i * hookSign j) (Hook.eps i j m s)
    (hookSign m) (hookSign s) (chartDensity C (axialSlot F s) (hookD m g))

#print axioms XuGap.NativeSchwartz.signed_eval
#print axioms XuGap.NativeSchwartz.axial_volume
end XuGap.NativeSchwartz
