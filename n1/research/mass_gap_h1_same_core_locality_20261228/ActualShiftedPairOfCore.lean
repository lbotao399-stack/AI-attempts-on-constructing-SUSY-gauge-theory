import XuGap.ActualShiftedPairAt
import XuGap.CoreShift
import XuGap.ActualSpectralPowerCore
import XuGap.ActualEnergyTranslationGenerator
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)

theorem actualGenerator_translate {j : Fin 4} {A : Module.End ℂ T.resolution.smooth}
    (hA : IsTranslationGenerator T j A) (y : Momentum) (x : T.resolution.smooth) :
    A (T.translate y x)=T.translate y (A x) := by
  apply Subtype.ext
  apply tendsto_nhds_unique
    ((T.cut_tendsto (A (T.translate y x):H)))
  apply (T.cut_tendsto (T.translate y (A x):H)).congr'
  apply Eventually.of_forall
  intro n
  change T.cut n (T.move y (A x:H)) = T.cut n (A (T.translate y x):H)
  have hh : Commute (T.move y) (T.cut n) := T.U_cut (splitPosition y) n
  rw [hA n (Nat.cast_nonneg n),← ContinuousLinearMap.mul_apply,← hh.eq,
    ContinuousLinearMap.mul_apply,hA n (Nat.cast_nonneg n)]
  change T.move y (T.read (momentumSymbol j n) x)=T.read (momentumSymbol j n) (T.move y x)
  rw [← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply]
  congr 1
  unfold JointSpectrum.move JointSpectrum.U
  rw [← T.mul (translationWave_bounded _) (momentum_bounded _ _),← T.mul (momentum_bounded _ _) (translationWave_bounded _)]
  exact congrArg T.read (funext fun _ => mul_comm _ _)

theorem actualN_translate (y : Momentum) (x : T.resolution.smooth) :
    actualN T (T.translate y x)=T.translate y (actualN T x) := by
  unfold actualN
  simp only [LinearMap.add_apply,Module.End.one_apply,actualGenerator_translate T (actualEnergyTranslationGenerator T)]
  exact (map_add (T.moveCore y) _ _).symm

omit [CompleteSpace H] in
theorem actualMoveCore_inverse (y : Momentum) (x : T.resolution.smooth) :
    T.translate (-y) (T.translate y x)=x := by
  apply Subtype.ext
  change T.move (-y) (T.move y x)=x
  rw [← ContinuousLinearMap.mul_apply,← T.move_add,neg_add_cancel,T.move_zero,ContinuousLinearMap.one_apply]

omit [CompleteSpace H] in
theorem actualShiftCore_gradedAction (N F : Module.End ℂ T.resolution.smooth)
    (hN : ∀ y x, N (T.translate y x)=T.translate y (N x)) (y : Momentum) :
    gradedAction N false (T.shiftCore y F)=T.shiftCore y (gradedAction N false F) := by
  apply LinearMap.ext
  intro x
  simp only [gradedAction_even,LinearMap.sub_apply]
  change N (T.translate y (F (T.translate (-y) x)))-T.translate y (F (T.translate (-y) (N x))) =
    T.translate y (N (F (T.translate (-y) x))-F (N (T.translate (-y) x)))
  rw [hN,hN]
  exact (map_sub (T.moveCore y) _ _).symm

theorem actualShiftCore_regular (F : Module.End ℂ T.resolution.smooth)
    (reg : EnergyRegular (actualN T) F) (y : Momentum) :
    EnergyRegular (actualN T) (T.shiftCore y F) := by
  have hpow (j : ℕ) : (((gradedAction (actualN T) false)^j) (T.shiftCore y F)) =
      T.shiftCore y (((gradedAction (actualN T) false)^j) F) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,actualShiftCore_gradedAction T _ _ (actualN_translate T)]
  intro j
  obtain ⟨C,hC,h⟩ := reg j
  refine ⟨C,hC,fun x => ?_⟩
  rw [hpow]
  change ‖T.translate y (((gradedAction (actualN T) false)^j) F (T.translate (-y) x))‖ ≤ C*‖actualN T x‖
  rw [T.translate_norm]
  have hh := h (T.translate (-y) x)
  rw [actualN_translate T,T.translate_norm] at hh
  exact hh

def actualShiftedPairOfCore (F G : Module.End ℂ T.resolution.smooth)
    (hF : ∀ x y : T.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ)
    (regF : EnergyRegular (actualN T) F) (regG : EnergyRegular (actualN T) G) (y : Momentum) :
    ActualShiftedPairAt T F G y where
  act := T.shiftCore y F
  adj := T.shiftCore y G
  formal x v := by
    change ⟪T.move y (F (T.translate (-y) x):H),(v:H)⟫_ℂ =
      ⟪(x:H),T.move y (G (T.translate (-y) v):H)⟫_ℂ
    rw [T.move_inner]
    change ⟪(F (T.translate (-y) x):H),(T.translate (-y) v:H)⟫_ℂ=⟪(x:H),T.move y (G (T.translate (-y) v):H)⟫_ℂ
    rw [hF]
    exact T.move_inner (-y) x (G (T.translate (-y) v)) |>.trans (by rw [neg_neg])
  forward x := by
    change T.move y (F (T.translate (-y) (T.translate y x)):H)=_
    rw [actualMoveCore_inverse T]
  back x := by
    change (F (T.translate (-y) x):H)=T.move (-y) (T.move y (F (T.translate (-y) x):H))
    rw [← ContinuousLinearMap.mul_apply,← T.move_add,neg_add_cancel,T.move_zero,ContinuousLinearMap.one_apply]
  regular := actualShiftCore_regular T F regF y
  adjRegular := actualShiftCore_regular T G regG y

#print axioms XuGap.actualGenerator_translate
#print axioms XuGap.actualN_translate
#print axioms XuGap.actualMoveCore_inverse
#print axioms XuGap.actualShiftCore_gradedAction
#print axioms XuGap.actualShiftCore_regular
#print axioms XuGap.actualShiftedPairOfCore
end XuGap
