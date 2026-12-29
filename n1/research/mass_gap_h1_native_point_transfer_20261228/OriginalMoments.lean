import D4Bridge.GridGap
import XuGap.OriginalAngularCollisionMoments851

/-! Compare the raw exterior scalar remainder with the finite angular measurements on the same ordered table. -/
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

theorem moments_observed
    (e : CollisionList Y s (SiteData.moments P₀ A₀ (cartesianTable d) O)) :
    observedMoments Y s P₀ A₀ O := by
  intro b p hp k a ha
  have r : SiteData.moments P₀ A₀ (cartesianTable d) O b p.1 p.2 :=
    (collision_samples Y s b).choose_spec.1 p hp _ e
  have u := finite_moments_iff.mp r k a ha
  let h := indexedMonomial (sampleDegree d b) a
  change Tendsto (fun t => SiteData.rate b t * uniformAngle.moment
    (O.angularError (cartesianModes d) P₀ A₀ p.1 p.2 k t) h) atTop (𝓝 0) at u
  refine u.congr' ?_
  filter_upwards [eventually_radial (A₀.pos k)] with t ht
  congr 1
  apply integral_congr_ae
  filter_upwards with ω
  rw [O.angularError_apply _ _ _ _ _ _ _ ht]
  rfl

theorem sampled_moments_iff :
    observedMoments Y s P₀ A₀ O ↔
    CollisionList Y s (SiteData.moments P₀ A₀ (cartesianTable d) O) :=
  ⟨observed_list, moments_observed⟩

def angularEstimate (P₀ : Separated I V) (A₀ : SiteData I V)
    (O : WilsonTable (AngularHilbert d) V) (a w : V) : Prop :=
  ∀ k : I, ∃ c δ : ℝ, 0 ≤ c ∧ 0 < δ ∧ ∀ᶠ t in atTop, ∀ᵐ ω : UnitSphere₃ ∂angularProbability,
    ‖A₀.obs k (relativeSite t ω.val) a w - P₀.eval k (O.value a w (sphereInput d ω) t)‖ ≤
      c * Real.exp (-δ*t)

theorem original_angular_observed {Q : Submodule ℂ V}
    (mem : CollisionSpace Y s Q)
    (raw : ∀ v w : V, v ∈ Q → w ∈ Q → angularEstimate P₀ A₀ O v w) :
    observedMoments Y s P₀ A₀ O := by
  letI : IsProbabilityMeasure uniformAngle.μ := angularProbability_prob
  exact moments_observed (originalAngular_collisionMoments Y s Q P₀ A₀
    (cartesianModes d) O (cartesianTable d) mem raw)

#print axioms XuGap.NativeSchwartz.moments_observed
#print axioms XuGap.NativeSchwartz.sampled_moments_iff
#print axioms XuGap.NativeSchwartz.angularEstimate
#print axioms XuGap.NativeSchwartz.original_angular_observed
end XuGap.NativeSchwartz
