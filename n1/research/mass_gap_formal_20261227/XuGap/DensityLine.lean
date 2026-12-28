import XuGap.ChartPosition
import XuGap.VectorSlot
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Directional differentiation of the translated physical matrix element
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
variable {f : HookFn} {v : V} {d : ℝ}


def PointMultiplet.axisEnd (F : PointMultiplet Z.fields.susy V τ) (j : HookIdx) :
    Module.End ℂ V := F.vectorEnd (hookUnit j)

theorem PointMultiplet.axis_eval (F : PointMultiplet Z.fields.susy V τ)
    (j : HookIdx) (v : V) :
    F.axisEnd j v = pauliRead j (fun x => F.deriv x.1 x.2 v) := by
  rw [axisEnd,F.vectorEnd_apply,PointMultiplet.vector]
  simp [hookUnit,EuclideanSpace.single_apply]

theorem MultipletChart.position_line (hd : 0 ≤ d) (j : HookIdx)
    (v : V) (x y : H) (a : Momentum) :
    HasLineDerivAt ℝ (C.positionEntry v d x y)
      (C.positionEntry (F.axisEnd j v) d x y a) a (hookUnit j) := by
  let L := ((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)).comp (J.transport a)
  have h := C.point_axis hd (hookUnit j) v 0
  rw [zero_smul,J.transport_zero] at h
  have b := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  rw [PointMultiplet.axisEnd,F.vectorEnd_apply]
  unfold HasLineDerivAt
  refine b.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change ⟪x,J.transport (a + t • hookUnit j) (C.full v d) y⟫_ℂ = _
  rw [J.transport_add]
  rfl

theorem hookD_line (f : HookFn) (j : HookIdx) (a : Momentum) :
    HasLineDerivAt ℝ (fun z => (f.val z : ℂ)) ((hookD j f).val a:ℂ) a (hookUnit j) :=
  (Complex.ofRealCLM.hasFDerivAt.comp a
    ((hook_diff f a).hasFDerivAt)).hasLineDerivAt (hookUnit j)

#print axioms XuGap.PointMultiplet.axis_eval
#print axioms XuGap.MultipletChart.position_line
#print axioms XuGap.hookD_line

end XuGap
