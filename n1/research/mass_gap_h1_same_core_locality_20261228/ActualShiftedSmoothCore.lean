import XuGap.ActualShiftedPairOfCore
import XuGap.GraphClosure
import XuGap.SpinBound
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)

theorem actualN_pow_translate (m : ℕ) (y : Momentum) (x : T.resolution.smooth) :
    ((actualN T)^m) (T.translate y x)=T.translate y (((actualN T)^m) x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,actualN_translate T]

theorem actualShiftCore_smear (F : Module.End ℂ T.resolution.smooth)
    (h : SmoothSmear (actualN T) F) (y : Momentum) :
    SmoothSmear (actualN T) (T.shiftCore y F) := by
  obtain ⟨m,C,hC,hF⟩ := h
  refine ⟨m,C,hC,fun x => ?_⟩
  change ‖T.translate y (F (T.translate (-y) x))‖ ≤ C*‖((actualN T)^m) x‖
  rw [T.translate_norm]
  have hh := hF (T.translate (-y) x)
  rw [actualN_pow_translate T,T.translate_norm] at hh
  exact hh

omit [CompleteSpace H] in
theorem actualShiftCore_formal (F G : Module.End ℂ T.resolution.smooth)
    (h : ∀ x y : T.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ)
    (z : Momentum) (x v : T.resolution.smooth) :
    ⟪(T.shiftCore z F x:H),(v:H)⟫_ℂ=⟪(x:H),(T.shiftCore z G v:H)⟫_ℂ := by
  change ⟪T.move z (F (T.translate (-z) x):H),(v:H)⟫_ℂ =
    ⟪(x:H),T.move z (G (T.translate (-z) v):H)⟫_ℂ
  rw [T.move_inner]
  change ⟪(F (T.translate (-z) x):H),(T.translate (-z) v:H)⟫_ℂ=⟪(x:H),T.move z (G (T.translate (-z) v):H)⟫_ℂ
  rw [h]
  simpa only [neg_neg] using T.move_inner (-z) x (G (T.translate (-z) v))

omit [CompleteSpace H] in
theorem actualShiftCore_forward (F : Module.End ℂ T.resolution.smooth) (z : Momentum)
    (x : T.resolution.smooth) :
    (T.shiftCore z F (T.translate z x):H)=T.move z (F x:H) := by
  change T.move z (F (T.translate (-z) (T.translate z x)):H)=_
  rw [actualMoveCore_inverse T]

omit [CompleteSpace H] in
theorem actualShiftCore_back (F : Module.End ℂ T.resolution.smooth) (z : Momentum)
    (x : T.resolution.smooth) :
    (F (T.translate (-z) x):H)=T.move (-z) (T.shiftCore z F x:H) := by
  change (F (T.translate (-z) x):H)=T.move (-z) (T.move z (F (T.translate (-z) x):H))
  rw [← ContinuousLinearMap.mul_apply,← T.move_add,neg_add_cancel,T.move_zero,ContinuousLinearMap.one_apply]

omit [CompleteSpace H] in
theorem actualGradedVariation_formal (Q F G : Module.End ℂ T.resolution.smooth)
    (hQ : Q.IsSymmetric)
    (hF : ∀ x y : T.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ)
    (p : Bool) (x y : T.resolution.smooth) :
    ⟪(gradedAction Q p F x:H),(y:H)⟫_ℂ =
      ⟪(x:H),((if p then 1 else -1 : ℂ) • gradedAction Q p G) y⟫_ℂ := by
  have hQ' (a b : T.resolution.smooth) : ⟪(Q a:H),(b:H)⟫_ℂ=⟪(a:H),(Q b:H)⟫_ℂ := hQ a b
  cases p
  · simp only [Bool.false_eq_true,if_false,gradedAction_even,neg_one_smul,LinearMap.neg_apply,
      LinearMap.sub_apply,Module.End.mul_apply,Submodule.coe_sub,Submodule.coe_neg,LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right,neg_one_mul,inner_sub_left,
      inner_sub_right,inner_neg_right,hQ',hF,neg_sub]
  · simp only [if_true,one_smul,gradedAction_odd,LinearMap.add_apply,Module.End.mul_apply,
      Submodule.coe_add,inner_add_left,inner_add_right,hQ',hF]
    abel

theorem actualGradedVariation_smear (Q F : Module.End ℂ T.resolution.smooth)
    (hQ : OrderOne (actualN T) Q) (hNQ : Commute (actualN T) Q)
    (hF : EnergyRegular (actualN T) F) (p : Bool) :
    SmoothSmear (actualN T) (gradedAction Q p F) := by
  obtain ⟨C,hC,hq⟩ := hQ
  obtain ⟨D,hD,hf⟩ := hF.control (actualPowerCore T) 0
  obtain ⟨K,hK,hf1⟩ := hF.control (actualPowerCore T) 1
  refine ⟨2,C*K+D*C,by positivity,fun x => ?_⟩
  have h1 : ‖Q (F x)‖ ≤ C*K*‖((actualN T)^2) x‖ := by
    have hh := hf1 x
    simp only [pow_one] at hh
    exact (hq (F x)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh hC)
  have h2 : ‖F (Q x)‖ ≤ D*C*‖((actualN T)^2) x‖ := by
    have hh := hf (Q x)
    simp only [pow_zero,Nat.zero_add,pow_one,Module.End.one_apply] at hh
    have he : actualN T (Q x)=Q (actualN T x) := DFunLike.congr_fun hNQ.eq x
    rw [he] at hh
    refine hh.trans ?_
    rw [mul_assoc,pow_succ',pow_one,Module.End.mul_apply]
    exact mul_le_mul_of_nonneg_left (hq _) hD
  rw [add_mul]
  cases p
  · exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  · exact (norm_add_le _ _).trans (add_le_add h1 h2)

#print axioms XuGap.actualN_pow_translate
#print axioms XuGap.actualShiftCore_smear
#print axioms XuGap.actualShiftCore_formal
#print axioms XuGap.actualShiftCore_forward
#print axioms XuGap.actualShiftCore_back
#print axioms XuGap.actualGradedVariation_formal
#print axioms XuGap.actualGradedVariation_smear
end XuGap
