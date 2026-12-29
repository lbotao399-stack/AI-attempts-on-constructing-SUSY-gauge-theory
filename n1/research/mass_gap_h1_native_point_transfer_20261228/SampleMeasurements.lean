import D4Bridge.CollisionSamples
import D4Bridge.AngleSamples
import XuGap.MomentExpansion

/-! Only scalar integrals of actual separated measurements against selected monomials occur in this criterion. Each spectator has its own tail. -/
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

def sampleMeasurement (P₀ : Separated I V) (A₀ : SiteData I V)
    (L : V →ₗ[ℂ] SlotSpace m) (T : PolynomialRows V d m) (k : I)
    (b : Bool) (v w : V) (a : AngleIndex (sampleDegree d b)) (t : ℝ) : ℂ :=
  SiteData.rate b t * ∫ ω : UnitSphere₃,
    (A₀.obs k (relativeSite t ω.val) v w - P₀.eval k (T.series t ω (L v) (L w))) *
      indexedMonomial (sampleDegree d b) a ω ∂angularProbability

theorem measurement_iff {L : V →ₗ[ℂ] SlotSpace m} {b : Bool} {v w : V} :
    SiteData.moments P₀ A₀ (cartesianTable d) (T.table.extend L) b v w ↔
      ∀ k, ∀ a ∈ sampleAngles (sampleDegree d b),
        Tendsto (sampleMeasurement P₀ A₀ L T k b v w a) atTop (𝓝 0) := by
  rw [finite_moments_iff]
  refine forall_congr' fun k => forall_congr' fun a => forall_congr' fun _ => ?_
  let O := T.table.extend L
  let h := indexedMonomial (sampleDegree d b) a
  change Tendsto (fun t => SiteData.rate b t * uniformAngle.moment
    (O.angularError (cartesianModes d) P₀ A₀ v w k t) h) atTop (𝓝 0) ↔ _
  apply tendsto_congr'
  filter_upwards [eventually_radial (A₀.pos k)] with t ht
  unfold sampleMeasurement
  congr 1
  apply integral_congr_ae
  filter_upwards with ω
  rw [O.angularError_apply _ _ _ _ _ _ _ ht]
  change (A₀.obs k (relativeSite t ω.val) v w -
    P₀.eval k ((T.table.extend L).value v w (sphereInput d ω) t)) * h ω = _
  rw [T.observation]

def sampleMeasurements (Y : SpecialTensor R) (s : V) (P₀ : Separated I V)
    (A₀ : SiteData I V) (L : V →ₗ[ℂ] SlotSpace m) (T : PolynomialRows V d m) : Prop :=
  ∀ b, ∀ p ∈ collisionSamples Y s b, ∀ k, ∀ a ∈ sampleAngles (sampleDegree d b),
    Tendsto (sampleMeasurement P₀ A₀ L T k b p.1 p.2 a) atTop (𝓝 0)

theorem samples_moments_iff {L : V →ₗ[ℂ] SlotSpace m} :
    CollisionList Y s (SiteData.moments P₀ A₀ (cartesianTable d) (T.table.extend L)) ↔
      sampleMeasurements Y s P₀ A₀ L T := by
  refine (samples_iff (Y := Y) (s := s) (p := SiteData.moments P₀ A₀ (cartesianTable d) (T.table.extend L)) ?_).trans ?_
  · intro b v w hv h
    exact moments_of_samples (Y := cartesianTable d) (O := T.table.extend L) (P₀ := P₀)
      (A₀ := A₀) (b := b) (S := collisionSamples Y s b) (v := v) (w := w) h hv
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => measurement_iff (T := T) (L := L)

theorem samples_ordered {L : V →ₗ[ℂ] SlotSpace m}
    (h : sampleMeasurements Y s P₀ A₀ L T) :
    OrderedOPE Y (cartesianModes d) (T.table.extend L) P₀ A₀.angular s :=
  (samples_moments_iff.mpr h).ordered euclideanFlows_axes

#print axioms XuGap.NativeSchwartz.sampleMeasurement
#print axioms XuGap.NativeSchwartz.measurement_iff
#print axioms XuGap.NativeSchwartz.sampleMeasurements
#print axioms XuGap.NativeSchwartz.samples_moments_iff
#print axioms XuGap.NativeSchwartz.samples_ordered
end XuGap.NativeSchwartz
