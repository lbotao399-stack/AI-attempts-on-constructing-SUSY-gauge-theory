import D4Bridge.TensorDomain
import D4Bridge.StressLabels
import XuGap.CoreMultiplet

/-! The chart and its countable restriction need only the original current adjoint at real tests. -/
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

theorem restrict_pair {U : SpinStress V} {κ : ℝ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (P : FieldCore F U M) (h : StressPair F U κ) :
    StressPair P.fields P.stressField κ := by
  refine ⟨h.nonzero,P.stress_identity h.first,?_⟩
  intro b i z
  exact Subtype.ext (h.other b i z)

theorem current_real (k : C.realTests) (κ : ℝ) (p : TripleIndex) :
    realReading Z (stressLabel C κ p) := by
  apply real_of_test
  intro f hf hr
  rw [← stress_matching C κ p f hf]
  simp only [MultipletChart.readTest,LinearMap.add_apply,LinearMap.smul_apply,
    k f hf hr,smul_zero,add_zero]
  have h := paired_cartesian F κ (.inl rfl) p.1 p.2.1 p.2.2 (C.test f).1
  exact (h false).add (h true)

#print axioms XuGap.NativeSchwartz.restrict_pair
#print axioms XuGap.NativeSchwartz.current_real
end XuGap.NativeSchwartz
