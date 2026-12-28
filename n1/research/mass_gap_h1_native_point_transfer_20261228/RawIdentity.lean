import D4Bridge.DualVolume

/-! In the weighted contraction, one integration by parts produces the
stress term and the second one stays in the axial divergence. -/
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

theorem signed_derivatives {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (i j k : Fin 4)
    (c : ℝ) (T L : Y) :
    tensorWeight i j k • (-T - c • L) =
      hookSign i • ((hookSign j * hookSign k) • T) +
      c • hookSign k • ((hookSign i * hookSign j) • L) := by
  unfold tensorWeight
  module

theorem weighted_raw (κ : ℝ) (i j k : Fin 4) (f : HookFn)
    (hf : HasCompactSupport f.val) :
    tensorWeight i j k •
      chartDensity C (D1.cart3 (D1.raw F true κ (fzStress F κ)) i j k) f =
      stressForm C κ j k (hookSign i • hookD i f) + D1.coeff true κ •
        dualDivergence (axialForm C) i j (hookSign k • hookD k f) := by
  rw [raw_chart C κ i j k f hf,map_smul,map_smul,stressForm,LinearMap.smul_apply,
    ← axial_volume C i j _ (hook_compact_deriv hf k)]
  exact signed_derivatives i j k _ _ _

theorem stress_tested (κ : ℝ) (i j k : Fin 4) (f : HookFn) (hf : HasCompactSupport f.val) :
    Z.fields.tensors (stressLabel C κ) (i,j,k) f =
      chartDensity C (cartesian (F.tensor (fzStress F κ) κ Complex.I) i j k) f := by
  exact (chart_even C _ (stress_even F κ Complex.I (i,j,k)) f hf).symm

#print axioms XuGap.NativeSchwartz.signed_derivatives
#print axioms XuGap.NativeSchwartz.weighted_raw
#print axioms XuGap.NativeSchwartz.stress_tested
end XuGap.NativeSchwartz
