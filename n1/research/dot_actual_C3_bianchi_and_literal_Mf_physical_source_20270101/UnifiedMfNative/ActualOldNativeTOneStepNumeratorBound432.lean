import ActualOldNativeTOneStepRemainderBound432
import ActualHistoryUniformRemainderBound432

/-! Actual local principal A_step from the same positive/negative
one-step filter, and exact original principal alias weight one. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section

theorem actualOldNativeOneStepPrincipalNumeratorBound432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)
    (p:HistMomentum)(w G:ℝ)(hw:0≤w)(hG:0≤G)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤w)
    (hGhat:∀i,‖S.Ghat (histScale step.L p) i‖≤G)(i:Fin 4):
    ‖histOneStepNumerator S step p i‖≤(actualOldNativeOneStepFilterConstant432 step.J w)^2*G:=by
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  let F:=actualOldNativeOneStepFilterConstant432 step.J w
  have hF:0≤F:=by unfold F actualOldNativeOneStepFilterConstant432 actualOldNativeBoxAliasConstant432 actualHistAliasLineConstant432;positivity
  have h:=actualOldNativeOneStepFilterBoth432 step hOdd p (histPrincipalAlias step.L step.hL) w hw hx hy i
  rw [histAliasPrincipalMomentum,actualHistAliasWeightPrincipal432] at h
  simp only [mul_one] at h
  unfold histOneStepNumerator
  rw [norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _≤((F*(step.L:ℝ))*(F*(step.L:ℝ))*G)/(step.L:ℝ)^2:=
      div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul h.1 h.2 (norm_nonneg _) (by positivity))
        (hGhat i) (norm_nonneg _) (by positivity)) (by positivity)
    _=_:=by unfold F;field_simp [hL.ne'] <;> ring

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeOneStepPrincipalNumeratorBound432
