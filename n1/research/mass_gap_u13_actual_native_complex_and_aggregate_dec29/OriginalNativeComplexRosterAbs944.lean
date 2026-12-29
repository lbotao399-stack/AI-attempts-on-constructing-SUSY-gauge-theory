import XuGap.OriginalNativeComplexRoster944

/-! Original actual finite physical complex compact roster has
absolute integrated density equal to the product of its true
single-link absolute masses. These are extracted normalized raw
factors, not the interacting physical signed measure. -/
namespace XuGap
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
noncomputable section

theorem originalComplexRosterAbsMass944 {K:Type*} [Fintype K]
    (β:ℂ) (κ:ℝ) (Q:K→SU2) :
    (∫ V:K→SU2,‖originalComplexRosterDensity944 β κ Q V‖
      ∂(Measure.pi fun _ :K=>gaugeHaar)) =
      (originalNativeBondZ944 (κ*β.re)/‖originalNativeComplexZ944 β κ‖)^Fintype.card K := by
  letI:MeasureSpace SU2:={toMeasurableSpace:=inferInstance,volume:=gaugeHaar}
  letI:IsProbabilityMeasure (volume:Measure SU2):=by change IsProbabilityMeasure gaugeHaar;infer_instance
  simp only [originalComplexRosterDensity944,norm_prod]
  change (∫ V:K→SU2,∏ k:K,‖originalNativeComplexDensity944 β κ (Q k) (V k)‖)=_
  rw [integral_fintype_prod_eq_prod K (E:=fun _=>SU2) (fun k u=>‖originalNativeComplexDensity944 β κ (Q k) u‖)]
  change (∏ k:K,∫ u:SU2,‖originalNativeComplexDensity944 β κ (Q k) u‖ ∂gaugeHaar)=_
  simp only [originalNativeComplexAbsMass944,Finset.prod_const,Finset.card_univ]

theorem originalComplexRosterStrip944 {K:Type*} [Fintype K]
    (β:ℂ) (κ:ℝ) (hκ:0<κ) (hY:1≤κ*β.re)
    (hsmall:((-κ*β.im)^2/2)*(originalNoiseMomentConstant944 2/(κ*β.re)^2)≤1/2)
    (hRadC:originalNativeComplexZ944 β κ=(2/Real.pi:ℝ) • originalNoiseBetaPartition944 β κ)
    (hRadR:originalNativeBondZ944 (κ*β.re)=(2/Real.pi)*originalCompactNoiseZ944 (κ*β.re))
    (Q:K→SU2):
    (∫ V:K→SU2,‖originalComplexRosterDensity944 β κ Q V‖
      ∂(Measure.pi fun _ :K=>gaugeHaar)) ≤
      Real.exp ((Fintype.card K:ℝ)*((β.im/β.re)^2*originalNoiseMomentConstant944 2)) := by
  obtain ⟨hZ,hBound⟩:=originalNativeComplexStrip944 β κ hκ hY hsmall hRadC hRadR
  have h:=hBound (1:SU2)
  rw [originalNativeComplexAbsMass944] at h
  rw [originalComplexRosterAbsMass944]
  have hy:0≤κ*β.re:=by linarith
  have hn:0≤originalNativeBondZ944 (κ*β.re)/‖originalNativeComplexZ944 β κ‖:=
    div_nonneg (originalNativeBondZPositive944 (κ*β.re) hy).le (norm_nonneg _)
  refine (pow_le_pow_left₀ hn h _).trans_eq ?_
  rw [Real.exp_nat_mul]

#print axioms originalComplexRosterAbsMass944
#print axioms originalComplexRosterStrip944
end
end XuGap
