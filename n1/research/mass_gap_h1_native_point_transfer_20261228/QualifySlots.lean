import D4Bridge.ProfileMoments
import D4Bridge.ProfileCollision
import D4Bridge.StableSurface
import D4Bridge.CollisionRepair

/-! From a single finite slot table to independent radial germs and exact tensor rows. The number of columns cannot increase. The finite part, mean and chosen primitive are preserved. -/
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

theorem qualify_slots (h : slotDefects P A P₀ O)
    (X : WilsonIdentity R (O.extend A.read) c s l)
    (err : observedMoments Y s P₀ A₀ (O.extend A.read))
    (surface : SurfaceRemainders Y (cartesianModes d) (O.extend A.read) s) :
    ∃ T : PolynomialRows V d m, T.n ≤ O.n ∧ EuclideanRows P A T ∧
      (∃ X' : WilsonIdentity R (T.table.extend A.read) c s l, X'.Y = X.Y) ∧
      sampleMeasurements Y s P₀ A₀ A.read T ∧
      SurfaceRemainders Y (cartesianModes d) (T.table.extend A.read) s := by
  obtain ⟨T,hf,mem,he⟩ := slot_expansion O
  have e : equalProfiles (O.extend A.read) (T.table.extend A.read) := slot_match A.read he
  have h₁ := tail_moments (T := T) (L := A.read) e err
  have h₂ := tail_surface e surface (slot_integrable (T := T) (O := O)
    (L := A.read) surface.local_c hf)
  obtain ⟨q,hq,hd⟩ := repair_slots h mem he
  obtain ⟨i,hi,_⟩ := hf
  have hn : T.n ≤ O.n := by simpa using Fintype.card_le_of_injective i hi
  exact ⟨remapRows T q,hn,hq,⟨identity_after_repair hd (tail_identity e X),rfl⟩,
    measurements_after_repair hd h₁, surface_after_repair q hd h₂⟩

#print axioms XuGap.NativeSchwartz.qualify_slots
end XuGap.NativeSchwartz
