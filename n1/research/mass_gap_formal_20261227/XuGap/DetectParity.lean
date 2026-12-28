import XuGap.DetectSmear
import XuGap.PointParity
import XuGap.ParityMix
import XuGap.TestReality

/-!
# Recover both homogeneous operators by grading and use real compact test labels
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)

def MultipletChart.allTests : Prop :=
  ∀ i : τ, ∃ f : SpaceTest, HasCompactSupport ⇑f ∧ (∀ z, conj (f z) = f z) ∧ (C.test f).1 = i

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R)

include P in
theorem MultipletChart.testSum_project (p : Bool) (f : SpaceTest) (v : V) :
    Z.fields.grade.project p (C.testSum f v) = (Z.fields.smear (C.label p v) f).act := by
  rw [testSum,map_add,Z.fields.grade.decompose (CoreField.grade_twice _ (Z.fields.odd_even _ f)),
    Z.fields.grade.decompose (CoreField.grade_twice _ (Z.fields.odd_even _ f)),P.label,P.label]
  cases p <;> simp

include P in
theorem MultipletChart.point_ext (k : C.realTests) (kt : C.allTests) {s v : V}
    (h : ∀ a b, C.point s a b = C.point v a b) : s = v := by
  apply F.detects
  intro i p
  obtain ⟨f,hf,hr,rfl⟩ := kt i
  have e := congrArg (Z.fields.grade.project p) (C.testSum_eq hf h)
  rw [C.testSum_project P,C.testSum_project P,← C.sample f hf,← C.sample f hf,
    k f hf hr,k f hf hr,smul_zero,add_zero,add_zero] at e
  exact e

#print axioms XuGap.MultipletChart.testSum_project
#print axioms XuGap.MultipletChart.point_ext

end XuGap
