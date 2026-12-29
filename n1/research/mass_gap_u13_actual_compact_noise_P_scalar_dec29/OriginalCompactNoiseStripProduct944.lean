import XuGap.OriginalCompactNoiseVariation944

namespace XuGap
open scoped BigOperators
open MeasureTheory
noncomputable section

/-- Original Components (1) actual strip. Each distinct extracted
noise factor has its own fixed positive κ, same actual β and radial
normalizer. Product is only of absolute density costs of the extracted
bond factors; interactions are not independently distributed. -/
theorem originalNoiseStripProduct944 {ι:Type} [Fintype ι]
    (β:ℂ) (κ:ι→ℝ) (Y:ℝ) (hY:1≤Y) (ha:Y/2≤β.re)
    (hb:|β.im|≤3*Y/(1+Real.log Y)^30)
    (hκ:∀ i,0<κ i) (hstart:∀ i,1≤κ i*β.re)
    (hsmall:∀ i,((-κ i*β.im)^2/2)*(originalNoiseMomentConstant944 2/(κ i*β.re)^2)≤1/2):
    ∏ i,(∫ x in (0:ℝ)..Real.pi,‖originalNoiseBetaDensity944 β (κ i) x‖) ≤
      Real.exp (36*originalNoiseMomentConstant944 2*(Fintype.card ι:ℝ)/(1+Real.log Y)^60):=by
  have hYp:0<Y:=by linarith
  have hap:0<β.re:=by linarith
  have hLog:0<1+Real.log Y:=by linarith [Real.log_nonneg hY]
  have hratio:|β.im/β.re|≤6/(1+Real.log Y)^30:=by
    rw [abs_div,abs_of_nonneg hap.le]
    apply (div_le_iff₀ hap).mpr
    refine hb.trans ?_
    have hh:=mul_le_mul_of_nonneg_right ha (by positivity:0≤6/(1+Real.log Y)^30)
    calc
      3*Y/(1+Real.log Y)^30=(Y/2)*(6/(1+Real.log Y)^30):=by ring
      _≤β.re*(6/(1+Real.log Y)^30):=hh
      _=6/(1+Real.log Y)^30*β.re:=mul_comm _ _
  have hq:(β.im/β.re)^2≤36/(1+Real.log Y)^60:=by
    have h:=pow_le_pow_left₀ (abs_nonneg _) hratio 2
    rw [sq_abs] at h
    convert h using 1
    rw [div_pow,←pow_mul]
    norm_num
  have hC:=originalNoiseMomentConstantNonneg944 2
  have hp(i:ι):
      (∫ x in (0:ℝ)..Real.pi,‖originalNoiseBetaDensity944 β (κ i) x‖)≤
      Real.exp (36*originalNoiseMomentConstant944 2/(1+Real.log Y)^60):=by
    refine (originalNoiseBetaActualStrip944 β (κ i) (hκ i) (hstart i) (hsmall i)).2.trans ?_
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_right hq hC
    convert hh using 1; ring
  calc
    _≤∏ _i:ι,Real.exp (36*originalNoiseMomentConstant944 2/(1+Real.log Y)^60):=
      Finset.prod_le_prod (fun i _=>intervalIntegral.integral_nonneg Real.pi_pos.le
        (fun x _=>norm_nonneg _)) (fun i _=>hp i)
    _=_:=by simp only [Finset.prod_const,Finset.card_univ,←Real.exp_nat_mul];congr 1;ring

#print axioms originalNoiseStripProduct944
end
end XuGap
