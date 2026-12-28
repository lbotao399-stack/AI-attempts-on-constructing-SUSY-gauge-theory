import D4Bridge.BasisOrbits
import D4Bridge.UniqueLorentz

/-! Express the tensor law using the parity of each measured copy and covariance on pure spinors in the original smooth core. -/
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
    {K : TensorBasis V}

def readBasis (C : MultipletChart Z F) (B : SpinKinematics Z.action) (K : TensorBasis V) :
    Prop :=
  (∀ k x, SingleParity F (K.L.odd k) (K.inject k x)) ∧
  ∀ g k u z, C.contravariant g (K.inject k (spinPairPower _ _ u z))
    (K.inject k (spinPairPower _ _ (B.matrix g u) (dottedMap (B.matrix g) z)))

variable {R : PointLorentz C B} (P : PointParity R)
include P in
theorem grade_iff_single (p : Bool) (v : V) :
    P.sign v = (if p then -v else v) ↔ SingleParity F p v := by
  constructor
  · intro h t
    have e := P.test t (!p) v
    rw [h] at e
    cases p <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false,
      map_neg] at e ⊢
    · linear_combination (norm := module) (1/2:ℂ) • e
    · linear_combination (norm := module) (-1/2:ℂ) • e
  · intro h
    apply F.detects
    intro t q
    have e := h t
    rw [P.test]
    cases p <;> cases q <;> simp_all only [Bool.not_false,Bool.not_true,
      Bool.false_eq_true,if_false,if_true,map_neg,neg_zero]

include P in
theorem basis_read_iff (det : slotDetection C) :
    TensorLaw P K ↔ readBasis C B K := by
  refine ⟨fun h => ⟨fun k x => (grade_iff_single P _ _).mp (h.grade k x),?_⟩,?_⟩
  · intro g k u z
    rw [← h.turn]
    exact R.field g _
  · rintro ⟨e,t⟩
    exact ⟨fun k x => (grade_iff_single P _ _).mpr (e k x),fun g k u z =>
      unique_image (labels_parity P.label) det (R.field g _) (t g k u z)⟩

#print axioms XuGap.NativeSchwartz.readBasis
#print axioms XuGap.NativeSchwartz.grade_iff_single
#print axioms XuGap.NativeSchwartz.basis_read_iff
end XuGap.NativeSchwartz
