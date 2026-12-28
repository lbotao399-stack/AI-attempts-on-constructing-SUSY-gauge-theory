import D4Bridge.ChartParity
import XuGap.PointEvaluation
import XuGap.TwistedJacobi

/-! The two compact slots can be separated by testing the grading on each side. The separation assumption concerns only the original smearing maps. -/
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

def slotDetection (C : MultipletChart Z F) : Prop :=
  ∀ (p : Bool) (v : V),
    (∀ f : SpaceTest, HasCompactSupport ⇑f → C.readTest p f v = 0) →
    ∀ t, F.smear t p v = 0

theorem part_zero {p : Bool} {v : V}
    (h : ∀ a b, C.partForm a b p v = 0) (f : SpaceTest) (hf : HasCompactSupport ⇑f) :
    C.readTest p f v = 0 := by
  apply LinearMap.ext
  intro b
  apply ext_inner_left ℂ
  intro a
  rw [LinearMap.zero_apply,inner_zero_right]
  have e : C.readTest p f v = (Z.fields.smear (C.label p v) f).act := C.sample f hf p v
  rw [e]
  change ⟪(a:H),((Z.fields.smear (C.label p v) f).act b:H)⟫_ℂ = 0
  rw [Z.fields.sample _ _ hf]
  have z (x : Momentum) : (Z.fields.form (C.label p v)).read x a b = 0 := by
    rw [← Z.translate (C.label p v) x (-x) a b,add_neg_cancel]
    exact h _ _
  simp [z]

theorem point_grade (par : testParity C) (v : V) (a b : J.resolution.smooth) :
    C.point v (Z.fields.grade.core a) (Z.fields.grade.core b) =
    C.partForm a b false v - C.partForm a b true v := by
  apply ((C.part_value _ _ false v).plus (C.part_value _ _ true v)).eq
    ((C.part_value a b false v).minus (C.part_value a b true v))
  intro f hf
  have e (p : Bool) :
      ⟪Z.fields.grade.core a,C.readTest p f v (Z.fields.grade.core b)⟫_ℂ =
      ⟪a,(if p then -C.readTest p f v else C.readTest p f v) b⟫_ℂ := by
    rw [← par p f hf v, Z.fields.grade.symmetric]
    rfl
  rw [e,e]
  simp [sub_eq_add_neg]

#print axioms XuGap.NativeSchwartz.slotDetection
#print axioms XuGap.NativeSchwartz.part_zero
#print axioms XuGap.NativeSchwartz.point_grade
end XuGap.NativeSchwartz
