import XuGap.OriginalShortTagFour851
import Mathlib.Tactic.Linarith
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {τ:Type} [Fintype τ]
/-- Fixed original four odd fields: actual conditional connected
four-source error is paid once; each further pair-tag cumulant
is quadratic in the two original pair errors. No field is retuned
to make the covariance vanish. -/
theorem originalShortTagFourError851 (p:τ→ℝ)(hp:∑ t,p t=1)(hpos:∀ t,0≤p t)
    (m₄ c₄:τ→ℂ)(a b:Fin 3→τ→ℂ)(sgn A B:Fin 3→ℂ)(C₄:ℂ)
    (e e₄:ℝ)(he:0≤e)
    (hsgn:∀ i,‖sgn i‖≤1)
    (hM:∀ t,m₄ t=c₄ t+∑ i,sgn i*(a i t*b i t))
    (ha:∀ i t,‖a i t-A i‖≤e)(hb:∀ i t,‖b i t-B i‖≤e)
    (hc:∀ t,‖c₄ t-C₄‖≤e₄):
    ‖originalShortTagMean851 p m₄-∑ i,sgn i*(originalShortTagMean851 p (a i)*originalShortTagMean851 p (b i))-C₄‖
      ≤ e₄+6*e^2:=by
  rw [originalShortTagFourIdentity851 p m₄ c₄ a b sgn hM]
  have hmean:‖originalShortTagMean851 p c₄-C₄‖≤e₄:=by
    rw [←originalShortTagMeanConst851 p hp C₄,←originalShortTagMeanSub851]
    exact originalShortTagMeanBound851 p hp hpos _ _ hc
  have hsum:‖∑ i,sgn i*originalShortTagCov851 p (a i) (b i)‖≤6*e^2:=by
    calc
      _≤∑ i,‖sgn i*originalShortTagCov851 p (a i) (b i)‖:=norm_sum_le _ _
      _≤∑ _i:Fin 3,2*e*e:=by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        calc
          _≤1*(2*e*e):=mul_le_mul (hsgn i) (originalShortTagCovBound851 p hp hpos (a i) (b i) (A i) (B i) e e he (ha i) (hb i)) (norm_nonneg _) zero_le_one
          _=_:=one_mul _
      _=_:=by simp;ring
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add hmean hsum)
#print axioms originalShortTagFourError851
end
end XuGap.NativeSchwartz
