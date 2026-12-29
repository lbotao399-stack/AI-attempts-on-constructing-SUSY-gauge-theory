import D4Bridge.PairSamples
import XuGap.PoleDifference

/-! Select finitely many entries of each displacement order before choosing any spectator, radius, truncation, or angular degree. -/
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

def requiredPair (Y : SpecialTensor R) (s : V) (b : Bool) (v w : V) : Prop :=
  ∀ p : Bool → V → V → Prop, CollisionList Y s p → p b v w

theorem pair_required (Y : SpecialTensor R) (s : V) :
    CollisionList Y s (requiredPair Y s) := by
  refine ⟨fun p hp => hp.scalar,?_,?_,?_,?_,?_⟩
  · exact fun u i => ⟨fun _ hp => (hp.slots u i).1,fun _ hp => (hp.slots u i).2⟩
  · exact fun u => ⟨fun _ hp => (hp.light u).1,fun _ hp => (hp.light u).2⟩
  · exact fun z j => ⟨fun _ hp => (hp.gradient z j).1,fun _ hp => (hp.gradient z j).2⟩
  · exact fun u j => ⟨fun _ hp => (hp.curl u j).1,fun _ hp => (hp.curl u j).2⟩
  exact fun u j => ⟨fun _ hp => (hp.two u j).1,fun _ hp => (hp.two u j).2⟩

def sampleSpace (Y : SpecialTensor R) (s : V) :=
  Submodule.span ℂ (Set.range (Y.collisionLabel s))

theorem collision_samples (Y : SpecialTensor R) (s : V) (b : Bool) :
    ∃ S : Finset (V × V), (∀ p ∈ S, requiredPair Y s b p.1 p.2) ∧
      S.card ≤ Module.finrank ℂ (sampleSpace Y s ⊗[ℂ] sampleSpace Y s) ∧
      ∀ v w, requiredPair Y s b v w → v ⊗ₜ[ℂ] w ∈ pairSpan S := by
  let W := sampleSpace Y s
  have h : CollisionSpace Y s W := fun i => Submodule.subset_span
    (Set.mem_range_self (f := Y.collisionLabel s) i)
  haveI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact pair_samples W _ (fun _ _ r => r _ h.list)

def collisionSamples (Y : SpecialTensor R) (s : V) (b : Bool) :=
  (collision_samples Y s b).choose

theorem samples_iff {p : Bool → V → V → Prop}
    (span : ∀ b v w, v ⊗ₜ[ℂ] w ∈ pairSpan (collisionSamples Y s b) →
      (∀ z ∈ collisionSamples Y s b, p b z.1 z.2) → p b v w) :
    CollisionList Y s p ↔ ∀ b, ∀ z ∈ collisionSamples Y s b, p b z.1 z.2 := by
  refine ⟨fun hp b z hz => (collision_samples Y s b).choose_spec.1 z hz p hp,fun h => ?_⟩
  exact (pair_required Y s).map (fun b v w t =>
    span b v w ((collision_samples Y s b).choose_spec.2.2 v w t) (h b))

#print axioms XuGap.NativeSchwartz.requiredPair
#print axioms XuGap.NativeSchwartz.pair_required
#print axioms XuGap.NativeSchwartz.sampleSpace
#print axioms XuGap.NativeSchwartz.collision_samples
#print axioms XuGap.NativeSchwartz.collisionSamples
#print axioms XuGap.NativeSchwartz.samples_iff
end XuGap.NativeSchwartz
