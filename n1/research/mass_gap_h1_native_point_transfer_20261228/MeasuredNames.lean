import D4Bridge.PointLabels
import XuGap.FieldNames
import XuGap.ParityMix

/-! Test parity identifies the indicated part of an ungraded point representative with each original compact smear. -/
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


theorem exhausts_of_points (par : testParity C) (h : pointLabels C) : C.exhausts := by
  intro i
  obtain ⟨v,hv⟩ := h i
  refine ⟨v,fun f hf => ?_⟩
  have e := congrArg (Z.fields.grade.project (Z.fields.parity i)) (origin_label hv hf)
  rw [Z.fields.grade.decompose (CoreField.grade_twice _ (Z.fields.odd_even i f)),
    if_pos rfl, map_add, Z.fields.grade.decompose (par false f hf v),
    Z.fields.grade.decompose (par true f hf v)] at e
  cases hi : Z.fields.parity i <;> simpa only [hi, Bool.false_eq_true, Bool.true_eq_false,
    if_true, if_false, add_zero, zero_add] using e.symm

#print axioms XuGap.NativeSchwartz.exhausts_of_points
end XuGap.NativeSchwartz
