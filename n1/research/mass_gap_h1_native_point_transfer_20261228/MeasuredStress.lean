import D4Bridge.TestedConservation
import D4Bridge.ChartLocality
import D4Bridge.FZTensors

/-! The local commutator of the measured tensor satisfies the hypotheses
of the stress conservation argument for every compact probe. -/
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

theorem measured_local (par : testParity C) (κ : ℝ) (j k : Fin 4) :
    Z.fields.densityLocal (stressForm C κ j k) := by
  intro a g hg f hf h
  rw [stressForm,LinearMap.smul_apply]
  exact (chart_local C par (stress_part_even (F:=F) κ j k) a g hg f hf h).smul_left _

def measuredProbe (par : testParity C) (κ : ℝ) (a : ι)
    (g : SpaceTest) (hg : HasCompactSupport ⇑g) :
    RaisedStress (Module.End ℂ J.resolution.smooth) (tsupport g) where
  T j k := (probeWord (Z.fields.smear a g).act).comp (stressForm C κ j k)
  conserve j f hf := by
    simp only [LinearMap.comp_apply,← map_sum,stress_conserve C κ j f hf,map_zero]
  locality j k := (measured_local C par κ j k).probe a g hg

theorem measured_ordinary (par : testParity C) (κ : ℝ) (a : ι) (g : SpaceTest)
    (hg : HasCompactSupport ⇑g) {R : ℝ} (hr : 0 < R)
    (hs : apart (hookShell R) (tsupport g)) (z : HookIdx → ℝ) (j : HookIdx) :
    ∑ k, (measuredProbe C par κ a g hg).T j k
        (hookChi R * hookD k (hookGrad.w (hookPotential R z) j)) =
      z j • (measuredProbe C par κ a g hg).T j 0 (hookChi R * hookD 0 (hookTheta R)) :=
  (measuredProbe C par κ a g hg).ordinary hr hs z j

#print axioms XuGap.NativeSchwartz.measured_local
#print axioms XuGap.NativeSchwartz.measuredProbe
#print axioms XuGap.NativeSchwartz.measured_ordinary
end XuGap.NativeSchwartz
