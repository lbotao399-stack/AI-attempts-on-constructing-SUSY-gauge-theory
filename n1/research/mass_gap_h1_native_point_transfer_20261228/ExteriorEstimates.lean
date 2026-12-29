import D4Bridge.OriginalMoments

/-! The raw angular error is needed only for the same finite list of ordered pairs used by the spatial tests. Its constants may depend on the spectator. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action}
variable {d : ℕ}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
attribute [local instance] poleAngles_compact
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {O : WilsonTable (AngularHilbert d) V} {s : V}
variable {R : PointLorentz C B} {Y : SpecialTensor R}
attribute [local instance] angularProbability_prob

def exteriorEstimates (Y : SpecialTensor R) (s : V) (P₀ : Separated I V)
    (A₀ : SiteData I V) (O : WilsonTable (AngularHilbert d) V) : Prop :=
  ∀ b, ∀ p ∈ collisionSamples Y s b, angularEstimate P₀ A₀ O p.1 p.2

theorem sample_angular_observed (raw : exteriorEstimates Y s P₀ A₀ O) :
    observedMoments Y s P₀ A₀ O := by
  letI : IsProbabilityMeasure uniformAngle.μ := angularProbability_prob
  apply moments_observed
  apply (samples_iff (Y := Y) (s := s)
    (p := SiteData.moments P₀ A₀ (cartesianTable d) O) ?_).mpr
  · intro b p hp
    exact (originalAngular_powerError (cartesianModes d) P₀ A₀ O b p.1 p.2
      (raw b p hp)).moments (cartesianTable d)
  · intro b v w hv h
    exact moments_of_samples (Y := cartesianTable d) (O := O) (P₀ := P₀) (A₀ := A₀)
      (b := b) (S := collisionSamples Y s b) (v := v) (w := w) h hv

theorem window_to_samples {Q : Submodule ℂ V}
    (mem : CollisionSpace Y s Q)
    (raw : ∀ v w : V, v ∈ Q → w ∈ Q → angularEstimate P₀ A₀ O v w) :
    exteriorEstimates Y s P₀ A₀ O := by
  intro b p hp
  have z : p.1 ∈ Q ∧ p.2 ∈ Q := (collision_samples Y s b).choose_spec.1 p hp _ mem.list
  exact raw p.1 p.2 z.1 z.2

#print axioms XuGap.NativeSchwartz.exteriorEstimates
#print axioms XuGap.NativeSchwartz.sample_angular_observed
#print axioms XuGap.NativeSchwartz.window_to_samples
end XuGap.NativeSchwartz
