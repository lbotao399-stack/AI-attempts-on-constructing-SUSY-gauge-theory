import ActualOldNativeBandFourierMomentUniform432
import ActualOldNativeBandErrorChooseSmall432
namespace Step17Source.Occupied.Marked
open scoped ENNReal
noncomputable section
theorem actualOldNativeCommonQuarterFromUniformMoment432 (M:ℝ≥0∞)(hM:M<∞)(K:ℝ)(hK:0<K):
    ∃η:ℝ,0<η∧∀P:ℝ≥0∞,P≤M→
      ENNReal.ofReal η*(ENNReal.ofReal (48*(2*K/(24:ℝ)^2))*P^2)≤1/4:=by
  let A:=ENNReal.ofReal (48*(2*K/(24:ℝ)^2))*M^2
  have hA:A≠∞:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simpa only [pow_two] using ENNReal.mul_ne_top hM.ne hM.ne)
  let η:=1/(4*(A.toReal+1))
  have hη:0<η:=by dsimp [η];positivity
  have hsmallE:ENNReal.ofReal η*A≤1/4:=by
    rw [←ENNReal.ofReal_toReal hA,←ENNReal.ofReal_mul hη.le]
    change ENNReal.ofReal (η*A.toReal)≤(1/4:ℝ≥0∞)
    rw [show (1/4:ℝ≥0∞)=ENNReal.ofReal (1/4:ℝ) by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)];norm_num]
    apply ENNReal.ofReal_le_ofReal
    dsimp [η]
    rw [one_div,mul_comm,←div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  refine ⟨η,hη,?_⟩
  intro P hP
  have hP2:P^2≤M^2:=by exact pow_le_pow_left' hP 2
  exact (mul_le_mul_left' (mul_le_mul_left' hP2 _) _).trans hsmallE
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCommonQuarterFromUniformMoment432
