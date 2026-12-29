import XuGap.ActualGroundCornerSpanCyclic
noncomputable section
open Set
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (hPair:∀ l q:List (ActualGroundAtom F),Commute (actualGroundAtomCorner l) (actualGroundAtomCorner q))
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)

theorem actualGroundCorner_normalNorm (A:H→L[ℂ]H) (hA:Commute A (ContinuousLinearMap.adjoint A)) (v:H):
    ‖ContinuousLinearMap.adjoint A v‖=‖A v‖:=by
  rw [ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_right,
    ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_right,
    ContinuousLinearMap.adjoint_adjoint]
  have h:=congrArg (fun B:H→L[ℂ]H=>B v) hA.eq
  exact congrArg (fun w:H=>Real.sqrt (⟪v,w⟫_ℂ).re) h

include hPair hDense hGround in
theorem actualGroundCorner_adjointNorm_le (X:H→L[ℂ]H)
    (hX:∀ l:List (ActualGroundAtom F),Commute X (actualGroundAtomCorner l))
    (hXg:S.cut 0 (ContinuousLinearMap.adjoint X F.vacuum)=ContinuousLinearMap.adjoint X F.vacuum):
    ‖ContinuousLinearMap.adjoint X F.vacuum‖≤‖X F.vacuum‖:=by
  let D:Submodule ℂ H:=(actualGroundCornerSpan F).map (actualGroundCornerEval (F.vacuum:H))
  let Y:=ContinuousLinearMap.adjoint X F.vacuum
  let c:=‖X F.vacuum‖
  have hD:↑D⊆{v:H|‖⟪v,Y⟫_ℂ‖≤‖v‖*c}:=by
    rintro _ ⟨A,hA,rfl⟩
    change ‖⟪A F.vacuum,Y⟫_ℂ‖≤‖A F.vacuum‖*c
    have hc:=actualGroundCornerSpan_comm X hX A hA
    change ‖⟪A F.vacuum,ContinuousLinearMap.adjoint X F.vacuum⟫_ℂ‖≤_
    rw [ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.mul_apply,hc.eq,
      ContinuousLinearMap.mul_apply,←ContinuousLinearMap.adjoint_inner_right]
    have hNorm:=actualGroundCorner_normalNorm A (actualGroundCornerSpan_normal hPair A hA) (F.vacuum:H)
    exact (norm_inner_le_norm _ _).trans_eq (by rw [hNorm,mul_comm])
  have hClosed:IsClosed {v:H|‖⟪v,Y⟫_ℂ‖≤‖v‖*c}:=
    isClosed_le (continuous_id.inner continuous_const).norm (continuous_norm.mul continuous_const)
  have hY:Y∈closure (↑D:Set H):=by
    change Y∈closure (↑((actualGroundCornerSpan F).map (actualGroundCornerEval (F.vacuum:H))):Set H)
    rw [actualGroundCornerSpan_cyclic (F:=F) hDense hGround]
    exact ⟨Y,hXg⟩
  have h:=closure_minimal hD hClosed hY
  change ‖⟪Y,Y⟫_ℂ‖≤‖Y‖*c at h
  rw [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  rw [abs_of_nonneg (sq_nonneg _)] at h
  change ‖Y‖≤c
  have hc:0≤c:=norm_nonneg _
  by_contra! hbad
  have hp:0<‖Y‖:=hc.trans_lt hbad
  exact (not_lt_of_ge h) (by simpa only [pow_two] using (mul_lt_mul_of_pos_left hbad hp))

#print axioms XuGap.actualGroundCorner_normalNorm
#print axioms XuGap.actualGroundCorner_adjointNorm_le
end XuGap
