import D4Bridge.SpinEntries
import D4Bridge.PointAction

/-! Both action laws on fields follow from the physical charge law, the grading and the measured orbit. -/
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
    {R : SpinSlots 1 5 →ₗ[ℂ] V}
    (par : testParity C) (det : slotDetection C) (cover : pointLabels C)
variable (d : B.chargeLaw)
include d in
theorem action_left (g : Λ) (x : WeylPair) (v : V) :
    pointAction par det cover g (spinEval x F.Q v) =
      spinEval (B.matrix g x) F.Q (pointAction par det cover g v) := by
  apply action_image
  intro a b
  rw [point_bracket par (Z.core_pair x) (spin_Q_entry C v x),
    point_bracket par (Z.core_pair (B.matrix g x)) (spin_Q_entry C _ _),
    spin_bar_covariant d,B.spin_covariant d,grade_transform,grade_transform,
    image_action par det cover g v,image_action par det cover g v]

include d in
theorem action_right (g : Λ) (x : WeylPair) (v : V) :
    pointAction par det cover g (F.rightHook.q x v) =
      F.rightHook.q (dottedMap (B.matrix g) x) (pointAction par det cover g v) := by
  have ad (u : WeylPair) : CoreAdjoint (Z.coreBar u) (Z.coreQ u) := by
    intro i j
    rw [← inner_conj_symm,← Z.core_pair,inner_conj_symm]
  apply action_image
  intro a b
  change _ = C.point (F.rightHook.q (conj (B.matrix g (conj x))) _) _ _
  have e := point_bracket par (ad (conj x)) (spin_bar_entry C v (conj x)) a b
  rw [starRingEnd_self_apply] at e
  rw [e,
    point_bracket par (ad _) (spin_bar_entry C _ _),
    spin_bar_covariant d,B.spin_covariant d,grade_transform,grade_transform,
    image_action par det cover g v,image_action par det cover g v]

#print axioms XuGap.NativeSchwartz.action_left
#print axioms XuGap.NativeSchwartz.action_right
end XuGap.NativeSchwartz
