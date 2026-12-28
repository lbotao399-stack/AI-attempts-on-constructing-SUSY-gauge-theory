import D4Bridge.LineCharacter

/-! The recovered quartic tensor is unique. In particular its choice cannot change any short-distance input. -/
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
    {R : SpinSlots 1 5 →ₗ[ℂ] V}
    (par : testParity C) (det : slotDetection C) (cover : pointLabels C)
include par det in
theorem tensor_unique {T : SpinSlots 1 5 →ₗ[ℂ] V}
    (base : R (dottedQuartic (spinUnit 0)) = F.Bstar) (q : C.quarticCovariance B R)
    (base' : T (dottedQuartic (spinUnit 0)) = F.Bstar) (q' : C.quarticCovariance B T) :
    R = T := by
  have eq (z : ℂ) : R (extremal 1 5 z) = T (extremal 1 5 z) := by
    have e := q (chartLift B false z) (spinUnit 0)
    have e' := q' (chartLift B false z) (spinUnit 0)
    rw [base,lift_matrix,chart_north,dottedQuartic_line] at e
    rw [base',lift_matrix,chart_north,dottedQuartic_line] at e'
    exact unique_image par det e e'
  apply LinearMap.ext
  intro x
  obtain ⟨s,_,h⟩ := extremal_finite 1 5 isOpen_univ univ_nonempty
  obtain ⟨c,r⟩ := h x
  rw [← r]
  simp only [map_sum,map_smul,eq]

variable (poly : diagonalOrbits C B) (ch : lineCharacter C B)

def recoveredQuartic : SpinSlots 1 5 →ₗ[ℂ] V :=
  (character_tensor par det cover poly ch).choose

theorem recovered_law :
    recoveredQuartic par det cover poly ch (dottedQuartic (spinUnit 0)) = F.Bstar ∧
    C.quarticCovariance B (recoveredQuartic par det cover poly ch) :=
  (character_tensor par det cover poly ch).choose_spec

#print axioms XuGap.NativeSchwartz.tensor_unique
#print axioms XuGap.NativeSchwartz.recoveredQuartic
#print axioms XuGap.NativeSchwartz.recovered_law
end XuGap.NativeSchwartz
