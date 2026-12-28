import XuGap.ChartTranslation

/-!
# Translation and parity of both charge actions on the current curl
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}


variable {e : ℝ} (C : MultipletChart Z F)

theorem ContinuumSector.core_translate (X : ContinuumSector J Λ ι) (he : 0 ≤ e)
    (x : Momentum) (y : H) :
    X.energy.core he (J.move x y) = J.translate x (X.energy.core he y) := by
  apply Subtype.ext
  change J.cut e (J.move x y) = J.move x (J.cut e y)
  rw [← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply]
  exact congrArg (fun A : H →L[ℂ] H => A y) (J.U_cut (splitPosition x) e).symm.eq

theorem ContinuumSector.Q_move (X : ContinuumSector J Λ ι) (he : 0 ≤ e)
    (b : Fin 2) (x : Momentum) :
    Commute (X.fields.susy.bandQ X.energy b e) (J.move x) := by
  rw [Superalgebra.bandQ,dif_pos he]
  apply ContinuousLinearMap.ext
  intro y
  change (X.fields.susy.Q b (X.energy.core he (J.move x y)) : H) = _
  rw [X.core_translate he,X.charge]
  rfl

theorem ContinuumSector.bar_move (X : ContinuumSector J Λ ι) (he : 0 ≤ e)
    (b : Fin 2) (x : Momentum) :
    Commute (X.fields.susy.bandBar X.energy b e) (J.move x) := by
  rw [Superalgebra.bandBar,dif_pos he]
  apply ContinuousLinearMap.ext
  intro y
  change (X.fields.susy.bar b (X.energy.core he (J.move x y)) : H) = _
  rw [X.core_translate he,X.chargeAdj]
  rfl

theorem MultipletChart.right_charge (he : 0 ≤ e) (b : Fin 2) (z : WeylPair)
    (x : Momentum) :
    Z.shell.shift e x (C.full (F.Q b (F.rightHook.currentCurl z)) e) =
      bandAct (Z.fields.susy.bandQ Z.energy b e) true
        (Z.shell.shift e x (C.full (F.rightHook.currentCurl z) e)) := by
  have h (f : τ) : F.smear f false (F.rightHook.currentCurl z) = 0 := by
    simp only [HookFrame.currentCurl,HookFrame.p,HookFrame.q,HookFrame.j,spinEval,
      PointMultiplet.rightHook,LinearMap.add_apply,LinearMap.smul_apply,
      map_sub,map_add,map_smul,F.hd,F.hbar,Bool.not_false,F.hJ,if_true,
      map_zero,smul_zero,add_zero,sub_zero]
  rw [C.shift he,C.shift he,C.oddQ he b h,J.transport_charge (Z.Q_move he b)]

theorem MultipletChart.left_charge (he : 0 ≤ e) (b : Fin 2) (z : WeylPair)
    (x : Momentum) :
    Z.shell.shift e x (C.full (F.bar b (F.leftHook.currentCurl z)) e) =
      bandAct (Z.fields.susy.bandBar Z.energy b e) true
        (Z.shell.shift e x (C.full (F.leftHook.currentCurl z) e)) := by
  have h (f : τ) : F.smear f false (F.leftHook.currentCurl z) = 0 := by
    simp only [HookFrame.currentCurl,HookFrame.p,HookFrame.q,HookFrame.j,spinEval,
      PointMultiplet.leftHook,LinearMap.add_apply,LinearMap.smul_apply,
      map_sub,map_add,map_smul,F.hd,F.hQ,Bool.not_false,F.hJ,if_true,
      map_zero,smul_zero,add_zero,sub_zero]
  rw [C.shift he,C.shift he,C.oddBar he b h,J.transport_charge (Z.bar_move he b)]

#print axioms XuGap.ContinuumSector.core_translate
#print axioms XuGap.ContinuumSector.Q_move
#print axioms XuGap.ContinuumSector.bar_move
#print axioms XuGap.MultipletChart.right_charge
#print axioms XuGap.MultipletChart.left_charge

end XuGap
