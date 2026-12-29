import D4Bridge.TailTables
import D4Bridge.SlotRepair
import D4Bridge.MomentRepair

/-! The measured moments can be imposed directly on the untrimmed table. Every angular argument agrees on one tail, independently of pair, angle and spectator. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped InnerProductSpace ComplexConjugate ENNReal Classical


variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {B₀ : TensorBasis V} {R : PointLorentz C B}
    {P : PointParity R} {Y : SpecialTensor R}
variable {m d : ℕ} {A : TensorWindow B₀ m}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
open scoped TensorProduct
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {T : PolynomialRows V d m} {s : V}
variable {l : V} {c : FinitePart}

attribute [local instance] poleAngles_compact
variable {T' : PolynomialRows V d m} {L : V →ₗ[ℂ] SlotSpace m}

variable {O : SlotTable (AngularHilbert d) V m}

def observedMoments (Y : SpecialTensor R) (s : V) (P₀ : Separated I V)
    (A₀ : SiteData I V) (O : WilsonTable (AngularHilbert d) V) : Prop :=
  ∀ b, ∀ p ∈ collisionSamples Y s b, ∀ k, ∀ a ∈ sampleAngles (sampleDegree d b),
    Tendsto (fun t => SiteData.rate b t * ∫ ω : UnitSphere₃,
      (A₀.obs k (relativeSite t ω.val) p.1 p.2 -
        P₀.eval k (O.value p.1 p.2 (sphereInput d ω) t)) *
          indexedMonomial (sampleDegree d b) a ω ∂angularProbability) atTop (𝓝 0)

theorem tail_moments {U : WilsonTable (AngularHilbert d) V}
    (h : equalProfiles U (T.table.extend L)) (err : observedMoments Y s P₀ A₀ U) :
    sampleMeasurements Y s P₀ A₀ L T := by
  intro b p hp k a ha
  refine (err b p hp k a ha).congr' ?_
  filter_upwards [h] with t ht
  dsimp only [sampleMeasurement]
  congr 1
  apply integral_congr_ae
  filter_upwards with ω
  rw [← ht p.1 p.2 (sphereInput d ω),T.observation]

#print axioms XuGap.NativeSchwartz.observedMoments
#print axioms XuGap.NativeSchwartz.tail_moments
end XuGap.NativeSchwartz
