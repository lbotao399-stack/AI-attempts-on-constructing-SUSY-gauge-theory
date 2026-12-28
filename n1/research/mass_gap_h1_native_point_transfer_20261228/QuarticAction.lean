import D4Bridge.BasisReadings
import D4Bridge.LineTensor
import XuGap.SpecialTensor

/-! Convert the two quartic conventions and propagate the parity of the reference current through its measured orbit. -/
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

theorem quartic_monomial (u : WeylPair) :
    dottedQuartic u = dottedMonomial 4 (conj u) :=
  spinPair_dotted 4 u (conj u)

include P det in
theorem quartic_rotates (h : C.quarticCovariance B T) (g : Λ) (u : WeylPair) :
    R.act g (T (dottedQuartic u)) = T (dottedQuartic (B.matrix g u)) :=
  unique_image (labels_parity P.label) det (R.field g _) (h g u)

include P det in
theorem quartic_even (base : T (dottedQuartic (spinUnit 0)) = F.Bstar)
    (h : C.quarticCovariance B T) (v : SpinSlots 1 5) : C.HasParity false (T v) := by
  have b : P.sign F.Bstar = F.Bstar := (grade_iff_single P false F.Bstar).mpr F.hEven
  have e (z : ℂ) : P.sign (T (extremal 1 5 z)) = T (extremal 1 5 z) := by
    have a := quartic_rotates P det h (chartLift B false z) (spinUnit 0)
    rw [base,lift_matrix,chart_north,dottedQuartic_line] at a
    rw [← a,← P.rotate,b]
  refine (C.parity_iff).mpr ⟨(grade_iff_single P false _).mp ?_, Or.inl (P.label _ _)⟩
  obtain ⟨s,_,hs⟩ := extremal_finite 1 5 isOpen_univ univ_nonempty
  obtain ⟨c,r⟩ := hs v
  rw [← r]
  simp only [map_sum,map_smul,e,Bool.false_eq_true,if_false]

#print axioms XuGap.NativeSchwartz.quartic_monomial
#print axioms XuGap.NativeSchwartz.quartic_rotates
#print axioms XuGap.NativeSchwartz.quartic_even
end XuGap.NativeSchwartz
