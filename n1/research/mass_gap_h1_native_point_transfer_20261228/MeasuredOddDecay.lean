import D4Bridge.OddProfileSource
import XuGap.NativeOriginalE4NormalizedTerminal948

/-! Verify the full odd operator estimate on both chiralities of the original normalized chart. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}

variable [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {κ : ℝ} {M : V →ₛₗ[starRingEnd ℂ] V} {v : ℂ}

theorem measured_odd_decay (A : C.axialCovariance B)
    (N : ActualNormalizedChart C κ M) (hv : v ≠ 0) (a : PhysicalCircles C v) :
    (∀ z : WeylPair, nativeE4CurlDecay C (F.rightHook.currentCurl z)) ∧
      (∀ z : WeylPair, nativeE4CurlDecay C (F.leftHook.currentCurl z)) := by
  obtain ⟨cap⟩ := B.has_cap
  obtain ⟨d,d'⟩ := a.both cap N.real (S:=1)
  have sharp := calibrated_odd_profiles N B hv a
  have lift := core_curl_criterion C B A hv d d' N.names.ward
  exact ⟨fun z => (lift z).1.mp (sharp z).1, fun z => (lift z).2.mp (sharp z).2⟩

#print axioms XuGap.NativeSchwartz.measured_odd_decay
end XuGap.NativeSchwartz
