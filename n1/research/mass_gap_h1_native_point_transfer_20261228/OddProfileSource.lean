import D4Bridge.CalibratedThreshold

/-! Use compact chart exhaustion on the actual pair of circles to recover both odd annular bounds. -/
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

theorem calibrated_odd_profiles (N : ActualNormalizedChart C κ M)
    (b : SpinKinematics Z.action) (hv : v ≠ 0) (a : PhysicalCircles C v) (z : WeylPair) :
    curlSharp C (F.rightHook.currentCurl z) ∧ curlSharp C (F.leftHook.currentCurl z) := by
  obtain ⟨cap⟩ := b.has_cap
  obtain ⟨r,r'⟩ := profile_pair cap N.real
    (fun y hy he => refined_profile (fine_of_ward N.names.ward) (Classical.choice (a y hy he)))
  exact fixed_chiral C hv r r' z

#print axioms XuGap.NativeSchwartz.calibrated_odd_profiles
end XuGap.NativeSchwartz
