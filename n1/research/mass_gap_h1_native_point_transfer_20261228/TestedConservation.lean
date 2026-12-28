import D4Bridge.ChartDerivative
import D4Bridge.EvenStress

/-! Read the four upper-index densities on the original test functions. The
distributional divergence uses the unraised test derivative. -/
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

set_option synthInstance.maxHeartbeats 110000

def stressForm (κ : ℝ) (j k : Fin 4) : Density J.resolution.smooth :=
  (hookSign j * hookSign k) • chartDensity C (readTwo (fzStress F κ) j k)

theorem stress_conserve (κ : ℝ) (j : Fin 4) (f : HookFn) (hf : HasCompactSupport f.val) :
    ∑ k, stressForm C κ j k (hookD k f) = 0 := by
  have h := congrArg (chartMap C f hf) (current_conservation F κ j)
  simp only [map_sum,map_smul,chart_by_parts,smul_neg,Finset.sum_neg_distrib,
    map_zero,neg_eq_zero] at h
  simp only [Complex.coe_smul] at h
  simp only [stressForm,LinearMap.smul_apply,mul_smul,← Finset.smul_sum,h,smul_zero]

theorem stress_part_even (κ : ℝ) (j k : Fin 4) :
    SingleParity F false (readTwo (fzStress F κ) j k) := by
  intro t
  change F.smear t true _ = 0
  simp only [readTwo,pauliRead_map,fz_even,pauliRead_zero]

def axialSlot (F : PointMultiplet Z.fields.susy V τ) (i : Fin 4) :=
  pauliRead i (fun x => F.J x.1 x.2)

theorem axial_part_even (i : Fin 4) :
    SingleParity F false (axialSlot F i) := by
  intro t
  simp [axialSlot,pauliRead_map,F.hJ,pauliRead_zero]

#print axioms XuGap.NativeSchwartz.stressForm
#print axioms XuGap.NativeSchwartz.stress_conserve
#print axioms XuGap.NativeSchwartz.stress_part_even
#print axioms XuGap.NativeSchwartz.axialSlot
#print axioms XuGap.NativeSchwartz.axial_part_even
end XuGap.NativeSchwartz
