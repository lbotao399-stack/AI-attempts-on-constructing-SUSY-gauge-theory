import XuGap.ActualShiftedSmoothCore
import XuGap.ActualSuperalgebraRep
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)

omit [CompleteSpace H] in
theorem actualMoveCore_add (x y : Momentum) :
    T.moveCore (x+y)=T.moveCore x*T.moveCore y := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact DFunLike.congr_fun (T.move_add x y) (v:H)

omit [CompleteSpace H] in
theorem actualShiftCore_add (x y : Momentum) (F : Module.End ℂ T.resolution.smooth) :
    T.shiftCore x (T.shiftCore y F)=T.shiftCore (x+y) F := by
  unfold JointSpectrum.shiftCore
  rw [actualMoveCore_add T,neg_add_rev,actualMoveCore_add T]
  simp only [mul_assoc]

omit [CompleteSpace H] in
theorem actualShiftCore_gradedAny (Q F : Module.End ℂ T.resolution.smooth)
    (hQ : ∀ y v, Q (T.translate y v)=T.translate y (Q v)) (p : Bool) (y : Momentum) :
    gradedAction Q p (T.shiftCore y F)=T.shiftCore y (gradedAction Q p F) := by
  cases p
  · exact actualShiftCore_gradedAction T Q F hQ y
  · apply LinearMap.ext
    intro x
    simp only [gradedAction_odd,LinearMap.add_apply]
    change Q (T.translate y (F (T.translate (-y) x)))+T.translate y (F (T.translate (-y) (Q x))) =
      T.translate y (Q (F (T.translate (-y) x))+F (Q (T.translate (-y) x)))
    rw [hQ,hQ]
    exact (map_add (T.moveCore y) _ _).symm

omit [CompleteSpace H] in
theorem actualShiftCore_grade (Γ F : Module.End ℂ T.resolution.smooth) (p : Bool)
    (hΓ : ∀ y x, Γ (T.translate y x)=T.translate y (Γ x))
    (hF : Γ*F=if p then -(F*Γ) else F*Γ) (y : Momentum) :
    Γ*T.shiftCore y F=if p then -(T.shiftCore y F*Γ) else T.shiftCore y F*Γ := by
  apply LinearMap.ext
  intro x
  have hh := DFunLike.congr_fun hF (T.translate (-y) x)
  cases p
  · simp only [Bool.false_eq_true,if_false,Module.End.mul_apply] at hh ⊢
    change Γ (T.translate y (F (T.translate (-y) x)))=T.translate y (F (T.translate (-y) (Γ x)))
    rw [hΓ y,hh,hΓ (-y)]
  · simp only [if_true,LinearMap.neg_apply,Module.End.mul_apply] at hh ⊢
    change Γ (T.translate y (F (T.translate (-y) x)))=-(T.translate y (F (T.translate (-y) (Γ x))))
    rw [hΓ y,hh,hΓ (-y)]
    exact map_neg (T.moveCore y) _

#print axioms XuGap.actualMoveCore_add
#print axioms XuGap.actualShiftCore_add
#print axioms XuGap.actualShiftCore_gradedAny
#print axioms XuGap.actualShiftCore_grade
end XuGap
