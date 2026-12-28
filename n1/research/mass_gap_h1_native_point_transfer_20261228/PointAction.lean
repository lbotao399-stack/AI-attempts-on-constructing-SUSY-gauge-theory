import D4Bridge.PointLabels

/-! When the original compact slots detect fields, the measured orbit determines an actual linear group action on V. -/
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

include par det in
theorem unique_image {g : Λ} {v w r : V}
    (a : C.contravariant g v w) (b : C.contravariant g v r) : w = r := by
  apply point_ext par det
  intro i j
  rw [← Z.action.transform_inv g i,← Z.action.transform_inv g j,← a,← b]

def pointAction : Λ →* Module.End ℂ V where
  toFun g :=
    { toFun := fun v => (point_closed cover g v).choose
      map_add' := by
        intro v w
        refine unique_image par det (point_closed cover g (v+w)).choose_spec ?_
        intro i j
        rw [C.point_add,C.point_add,(point_closed cover g v).choose_spec,
          (point_closed cover g w).choose_spec]
      map_smul' := by
        intro c v
        refine unique_image par det (point_closed cover g (c • v)).choose_spec ?_
        intro i j
        change C.point (c • v) i j = C.point (c • _) _ _
        rw [C.point_scale,C.point_scale,(point_closed cover g v).choose_spec] }
  map_one' := by
    apply LinearMap.ext
    intro v
    refine unique_image par det (point_closed cover 1 v).choose_spec ?_
    intro i j
    have e (i : J.resolution.smooth) : Z.action.transform 1 i = i :=
      Subtype.ext (Z.action.one i)
    rw [e,e]
    rfl
  map_mul' := by
    intro a b
    apply LinearMap.ext
    intro v
    refine unique_image par det (point_closed cover (a*b) v).choose_spec ?_
    intro i j
    have e (i : J.resolution.smooth) :
        Z.action.transform (a*b) i = Z.action.transform a (Z.action.transform b i) :=
      Subtype.ext (Z.action.product a b i)
    rw [e,e,(point_closed cover b v).choose_spec,
      (point_closed cover a (point_closed cover b v).choose).choose_spec]
    rfl

theorem image_action (g : Λ) (v : V) :
    C.contravariant g v (pointAction par det cover g v) :=
  (point_closed cover g v).choose_spec

theorem action_image {g : Λ} {v w : V} (h : C.contravariant g v w) :
    pointAction par det cover g v = w :=
  unique_image par det (image_action par det cover g v) h

#print axioms XuGap.NativeSchwartz.unique_image
#print axioms XuGap.NativeSchwartz.pointAction
#print axioms XuGap.NativeSchwartz.image_action
#print axioms XuGap.NativeSchwartz.action_image
end XuGap.NativeSchwartz
