import D4Bridge.PointBrackets
import XuGap.ChargeFrame

/-! Evaluate each chiral variation at arbitrary spinor and derive the adjoint transformation from the two charged components. -/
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

theorem spin_Q_entry (C : MultipletChart Z F) (v : V) (x : WeylPair) (p : Bool)
    (f : SpaceTest) :
    C.readTest (!p) f (spinEval x F.Q v) =
      rotatedAction (Z.coreQ x) p (C.readTest p f v) := by
  simp only [spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,C.readQ,
    ContinuumSector.coreQ,Superalgebra.undotted,rotatedAction,grade_add,gradedAction_scalar]
  module

theorem spin_bar_entry (C : MultipletChart Z F) (v : V) (x : WeylPair) (p : Bool)
    (f : SpaceTest) :
    C.readTest (!p) f (F.rightHook.q (conj x) v) =
      rotatedAction (Z.coreBar x) p (C.readTest p f v) := by
  simp only [HookFrame.q,PointMultiplet.rightHook,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,C.readBar,ContinuumSector.coreBar,
    Superalgebra.dotted,rotatedAction,grade_add,gradedAction_scalar]
  module

theorem spin_bar_covariant [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    (d : B.chargeLaw) (g : Λ) (x : WeylPair) (b : J.resolution.smooth) :
    Z.coreBar (B.matrix g x) (Z.action.transform g b) =
    Z.action.transform g (Z.coreBar x b) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨a,rfl⟩ : ∃ a, Z.action.transform g a = y :=
    ⟨_,Z.action.transform_inv g y⟩
  rw [← Z.core_pair,B.spin_covariant d,Z.action.transform_inner,
    Z.action.transform_inner,Z.core_pair]

theorem grade_transform (Z : ContinuumSector J Λ ι) (g : Λ) (a : J.resolution.smooth) :
    Z.fields.grade.core (Z.action.transform g a) =
      Z.action.transform g (Z.fields.grade.core a) :=
  Subtype.ext (Z.gradedMotion g a)

#print axioms XuGap.NativeSchwartz.spin_Q_entry
#print axioms XuGap.NativeSchwartz.spin_bar_entry
#print axioms XuGap.NativeSchwartz.spin_bar_covariant
#print axioms XuGap.NativeSchwartz.grade_transform
end XuGap.NativeSchwartz
