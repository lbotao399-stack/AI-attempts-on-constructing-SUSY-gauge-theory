import D4Bridge.QuarticAction

/-! A quartic measured on the spinor chart supplies the special tensor uniquely, including its parity on all linear combinations. -/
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
    {R : PointLorentz C B} (P : PointParity R)

variable (det : slotDetection C) {T : SpinSlots 1 5 →ₗ[ℂ] V}

def measuredQuartic (base : T (dottedQuartic (spinUnit 0)) = F.Bstar)
    (h : C.quarticCovariance B T) : SpecialTensor R where
  table := T
  anchor := by rwa [quartic_monomial,spinUnit_real] at base
  even := quartic_even P det base h
  rotate := by
    intro g d
    have a := quartic_rotates P det h g (conj d)
    rw [quartic_monomial,quartic_monomial,show conj (conj d) = d by simp] at a
    exact a

theorem quartic_chart (Y : SpecialTensor R) :
    Y.table (dottedQuartic (spinUnit 0)) = F.Bstar ∧ C.quarticCovariance B Y.table := by
  constructor
  · rw [quartic_monomial,spinUnit_real,Y.anchor]
  intro g u
  rw [quartic_monomial,quartic_monomial]
  have h := Y.rotate g (conj u)
  have d : dottedMap (B.matrix g) (conj u) = conj (B.matrix g u) := by
    change conj (B.matrix g (conj (conj u))) = _
    simp
  rw [d] at h
  rw [← h]
  exact R.field g _

include P det in
theorem special_unique (Y Y' : SpecialTensor R) : Y = Y' := by
  obtain ⟨a,h⟩ := quartic_chart Y
  obtain ⟨a',h'⟩ := quartic_chart Y'
  have e := tensor_unique (labels_parity P.label) det a h a' h'
  cases Y
  cases Y'
  congr

#print axioms XuGap.NativeSchwartz.measuredQuartic
#print axioms XuGap.NativeSchwartz.quartic_chart
#print axioms XuGap.NativeSchwartz.special_unique
end XuGap.NativeSchwartz
