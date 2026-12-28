import D4Bridge.FixedNormalization
import XuGap.TranslationLimit

/-! Identify the physical stress used in the continuum statement on compact tests. Derive its evenness and divergence identity directly from the original multiplet. -/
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


theorem normalized_conservation (κ : ℝ) : F.stressConserved (fzStress F κ) := by
  intro j
  have e (k : HookIdx) (v : V) : F.axisEnd k v = currentPartial F k v :=
    F.axis_eval _ _
  simp only [upperStress,map_smul,e,Complex.ofReal_mul,mul_smul,← Finset.smul_sum,
    current_conservation F κ j,smul_zero]

theorem normalization_of_charge (κ : ℝ) (n : C.translationLimit (fzStress F κ)) :
    StressNormalization C (fzStress F κ) :=
  ⟨fun x y t => fz_even F κ t x y,normalized_conservation κ,n⟩

theorem native_current (C : MultipletChart Z F) (κ : ℝ) (j k : HookIdx)
    {f : HookFn} (hf : HasCompactSupport f.val) :
    C.stressTwo (fzStress F κ) j k f = stressForm C κ j k f := by
  rw [MultipletChart.stressTwo,upperStress,map_smul,
    LinearMap.smul_apply,Complex.coe_smul,stressForm,LinearMap.smul_apply,C.onHooks_sample _ hf,
    chartDensity,LinearMap.add_apply,Z.fields.hook_compact _ f hf,
    Z.fields.hook_compact _ f hf]

#print axioms XuGap.NativeSchwartz.normalized_conservation
#print axioms XuGap.NativeSchwartz.normalization_of_charge
#print axioms XuGap.NativeSchwartz.native_current
end XuGap.NativeSchwartz
