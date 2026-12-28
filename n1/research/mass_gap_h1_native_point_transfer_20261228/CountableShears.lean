import D4Bridge.PointOrbitContinuity
import D4Bridge.CountableTranslate
import D4Bridge.OrbitPivot

/-! Spin-matrix descent and countable coverage along one family characterize the full polynomial condition. -/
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

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}

def countableShears (B : SpinKinematics Z.action) (A : Λ →* Module.End ℂ V) : Prop :=
  ∀ v, ∃ P : ℕ → Submodule ℂ V, (∀ n, FiniteDimensional ℂ (P n)) ∧
    ∀ z, ∃ n, A (upperLift B z) v ∈ P n

variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (par : testParity C) (det : slotDetection C) (cover : pointLabels C)
    (fac : spinFactors B (pointAction par det cover))
    (ct : countableShears B (pointAction par det cover))

include par det cover fac ct in
theorem upper_finite : finiteFamily (pointAction par det cover) (upperLift B) := by
  let T := fun z => pointAction par det cover (upperLift B z)
  have one : T 0 = 1 :=
    (fac _ 1 (by rw [upper_matrix,upper_identity,map_one])).trans (map_one _)
  have mul (z w : ℂ) : T (z+w) = T z * T w := by
    unfold T
    rw [← map_mul]
    apply fac
    rw [map_mul,upper_matrix,upper_matrix,upper_matrix,upper_product]
  intro v
  obtain ⟨P,d,h⟩ := ct v
  exact measured_finite one mul (point_injective par det) v
    (upper_read_continuous par det cover fac v) P d h

include par det cover fac ct in
theorem upper_continuous : continuousShears B (pointAction par det cover) := by
  intro v
  obtain ⟨P,d,h⟩ := upper_finite par det cover fac ct v
  exact measured_continuous (T := fun z => pointAction par det cover (upperLift B z))
    (point_injective par det) v (upper_read_continuous par det cover fac v) P h

include par det cover in
theorem diagonal_iff_countable : diagonalOrbits C B ↔
    spinFactors B (pointAction par det cover) ∧ countableShears B (pointAction par det cover) := by
  rw [diagonal_iff_finite par det cover]
  constructor
  · rintro ⟨f,_,h⟩
    refine ⟨f,fun v => ?_⟩
    obtain ⟨P,d,hv,e⟩ := h v
    exact ⟨fun _ => P,fun _ => d,fun z => ⟨0,e _ v hv⟩⟩
  · rintro ⟨f,k⟩
    exact ⟨f,upper_continuous par det cover f k,finite_full_orbit (upper_finite par det cover f k) f⟩

#print axioms XuGap.NativeSchwartz.countableShears
#print axioms XuGap.NativeSchwartz.upper_finite
#print axioms XuGap.NativeSchwartz.upper_continuous
#print axioms XuGap.NativeSchwartz.diagonal_iff_countable
end XuGap.NativeSchwartz
