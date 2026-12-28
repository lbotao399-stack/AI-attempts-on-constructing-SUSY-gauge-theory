import D4Bridge.ChartOrigin
import XuGap.OriginBar

/-! Two homogeneous commutators on the common domain give a single graded point formula on arbitrary field vectors. -/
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

theorem point_bracket (par : testParity C) {v w : V}
    {X Y : Module.End ℂ J.resolution.smooth} (ad : CoreAdjoint X Y)
    (hv : ∀ (p : Bool) (f : SpaceTest),
      C.readTest (!p) f w = rotatedAction X p (C.readTest p f v))
    (a b : J.resolution.smooth) :
    C.point w a b = descentPhase * (C.point v (Y a) b -
      C.point v (Z.fields.grade.core a) (Z.fields.grade.core (X b))) := by
  rw [point_grade par]
  have h₀ : C.partForm a b true w =
      descentPhase * (C.partForm (Y a) b false v - C.partForm a (X b) false v) := by
    apply (C.part_value a b true w).eq (((C.part_value (Y a) b false v).minus
      (C.part_value a (X b) false v)).times descentPhase)
    intro f _
    rw [show C.readTest true f w = _ from hv false f,rotatedAction,
      LinearMap.smul_apply,gradedAction_even,LinearMap.smul_apply,LinearMap.sub_apply,
      Module.End.mul_apply,Module.End.mul_apply,inner_smul_right,inner_sub_right]
    rw [← inner_conj_symm _ (X _), ad, inner_conj_symm]
  have h₁ : C.partForm a b false w =
      descentPhase * (C.partForm (Y a) b true v + C.partForm a (X b) true v) := by
    apply (C.part_value a b false w).eq (((C.part_value (Y a) b true v).plus
      (C.part_value a (X b) true v)).times descentPhase)
    intro f _
    rw [show C.readTest false f w = _ from hv true f,rotatedAction,
      LinearMap.smul_apply,gradedAction_odd,LinearMap.smul_apply,LinearMap.add_apply,
      Module.End.mul_apply,Module.End.mul_apply,inner_smul_right,inner_add_right]
    rw [← inner_conj_symm _ (X _), ad, inner_conj_symm]
  change C.partForm a b false w + C.partForm a b true w =
    descentPhase * ((C.partForm (Y a) b false v + C.partForm (Y a) b true v) - _)
  rw [h₀,h₁]
  ring

#print axioms XuGap.NativeSchwartz.point_bracket
end XuGap.NativeSchwartz
