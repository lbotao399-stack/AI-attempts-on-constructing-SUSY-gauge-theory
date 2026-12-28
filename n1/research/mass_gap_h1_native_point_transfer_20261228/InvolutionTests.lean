import D4Bridge.PointInvolution

/-! The origin grading has the required action on both test slots and commutes with the field action. Only the physical grading is used. -/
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

variable (par : testParity C) (det : slotDetection C) (cover : pointLabels C)

theorem point_sign_test (t : τ) (p : Bool) (v : V) :
    F.smear t p (pointSign par det cover v) =
      if p then -F.smear t p v else F.smear t p v := by
  let u := pointSign par det cover v
  have low (a b : J.resolution.smooth) : C.partForm a b false u + C.partForm a b true u =
      C.partForm a b false v - C.partForm a b true v :=
    (point_sign par det cover v a b).trans (point_grade par v a b)
  have high (a b : J.resolution.smooth) : C.partForm a b false u - C.partForm a b true u =
      C.partForm a b false v + C.partForm a b true v := by
    have r (x : J.resolution.smooth) : Z.fields.grade.core (Z.fields.grade.core x) = x :=
      Subtype.ext (Z.fields.grade.involution x)
    rw [← point_grade par,show u = pointSign par det cover v from rfl, point_sign,r,r]
    rfl
  change F.smear t p u = _
  cases p
  · rw [if_neg (by decide : ¬false = true),← sub_eq_zero,← map_sub]
    apply det _ _ (part_zero ?_) t
    intro a b
    rw [map_sub]
    linear_combination (low a b)/2 + (high a b)/2
  · rw [if_pos rfl,← add_eq_zero_iff_eq_neg,← map_add]
    apply det _ _ (part_zero ?_) t
    intro a b
    rw [map_add]
    linear_combination (low a b)/2 - (high a b)/2

theorem point_sign_rotate (g : Λ) (v : V) :
    pointAction par det cover g (pointSign par det cover v) =
      pointSign par det cover (pointAction par det cover g v) := by
  apply action_image par det cover
  intro a b
  have r (x : J.resolution.smooth) :
      Z.fields.grade.core (Z.action.transform g x) =
        Z.action.transform g (Z.fields.grade.core x) :=
    Subtype.ext (Z.gradedMotion g x)
  rw [point_sign,point_sign,r,r]
  exact image_action par det cover g v _ _

#print axioms XuGap.NativeSchwartz.point_sign_test
#print axioms XuGap.NativeSchwartz.point_sign_rotate
end XuGap.NativeSchwartz
