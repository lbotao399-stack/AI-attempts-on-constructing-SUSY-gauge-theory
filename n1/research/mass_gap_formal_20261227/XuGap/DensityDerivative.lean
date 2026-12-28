import XuGap.DensityLine
import XuGap.CoreCutTest
import XuGap.ChartLocalTest

/-!
# Physical translation acts by the negative derivative on compact tests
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


theorem MultipletChart.position_parts (hd : 0 ≤ d) (j : HookIdx)
    (v : V) (hf : HasCompactSupport f.val) (x y : H) :
    (∫ a, (f.val a:ℂ) * C.positionEntry (F.axisEnd j v) d x y a) =
      -∫ a, ((hookD j f).val a:ℂ) * C.positionEntry v d x y a :=
  integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) (v := hookUnit j)
    (f := fun a => (f.val a:ℂ)) (f' := fun a => ((hookD j f).val a:ℂ))
    (g := C.positionEntry v d x y) (g' := C.positionEntry (F.axisEnd j v) d x y)
    (C.position_integrable v x y hd (compact_hookD j hf))
    (C.position_integrable _ x y hd hf) (C.position_integrable v x y hd hf)
    (hookD_line f j) (C.position_line hd j v x y)

theorem MultipletChart.test_derivative (j : HookIdx) (v : V)
    (hf : HasCompactSupport f.val) :
    C.onHooks (F.axisEnd j v) f = -C.onHooks v (hookD j f) := by
  obtain ⟨A,ha⟩ := C.test_back (F.axisEnd j v) hf
  obtain ⟨B,hb⟩ := C.test_back_neg v (compact_hookD j hf)
  apply J.core_from_bands ha hb
  intro d hd x y
  rw [LinearMap.neg_apply,inner_neg_right,C.position_sample _ _ _ hd hf,
    C.position_sample _ _ _ hd (compact_hookD j hf),C.position_parts hd j v hf]

#print axioms XuGap.MultipletChart.position_parts
#print axioms XuGap.MultipletChart.test_derivative

end XuGap
