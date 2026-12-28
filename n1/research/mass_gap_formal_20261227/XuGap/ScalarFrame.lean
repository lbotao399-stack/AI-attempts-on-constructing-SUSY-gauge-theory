import XuGap.CenteredSite
import XuGap.PointEvaluation
import XuGap.LorentzCoreMap

/-!
# The scalar unit in every spin frame

The compact smears fix the smooth matrix elements at the origin.
The grading and the zero boost weight then follow from involutivity
and unitarity on that same domain.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable {one s f : V} {u y : WeylPair} {T : SpinFrame Z u y}
    (k : ScalarIdentity F one) (h : C.normalizedUnit one)

include k h in
theorem MultipletChart.unit_parity : C.HasParity false one := by
  refine ⟨k.even, fun g hg => ?_⟩
  have sq : Z.fields.grade.core * Z.fields.grade.core = 1 :=
    LinearMap.ext fun x => Subtype.ext (Z.fields.grade.involution x)
  rw [h g hg,mul_smul_comm,mul_one,smul_mul_assoc,sq]
  rfl

include k h in
theorem MultipletChart.unit_entry (i l : J.resolution.smooth) :
    C.point one i l = ⟪i,l⟫_ℂ := by
  have e : OriginValue (fun g => (∫ x, g x) * ⟪i,l⟫_ℂ) ⟪i,l⟫_ℂ :=
    ⟨fun _ => ⟪i,l⟫_ℂ, continuous_const, rfl, fun _ _ => integral_mul_const _ _⟩
  apply ((C.part_value i l false one).plus (C.part_value i l true one)).eq e
  intro g hg
  have a : C.readTest true g one = 0 := by
    have t : ∀ f, F.smear f true one = 0 := k.even
    simp only [readTest,LinearMap.add_apply,LinearMap.smul_apply,t,smul_zero,add_zero]
  rw [h g hg,a,LinearMap.zero_apply,inner_zero_right,add_zero,LinearMap.smul_apply,
    Module.End.one_apply,inner_smul_right]

include k h in
theorem SpinFrame.component.restore_scalar (v : ℂ)
    (d : T.component C 0 (s-v • one) f) :
    T.component C 0 s (f+v • one) := by
  intro E i l
  have hs : C.point s i l = C.point (s-v • one) i l + v * ⟪i,l⟫_ℂ := by
    conv_lhs => rw [← sub_add_cancel s (v • one),C.point_add,C.point_scale,C.unit_entry k h]
  rw [C.point_add,C.point_scale,C.unit_entry k h,Z.action.transform_inner,d E,hs]
  simp [boostFactor]

#print axioms XuGap.MultipletChart.unit_parity
#print axioms XuGap.MultipletChart.unit_entry
#print axioms XuGap.SpinFrame.component.restore_scalar

end XuGap
