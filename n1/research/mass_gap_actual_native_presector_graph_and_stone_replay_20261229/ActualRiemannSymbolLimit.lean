import XuGap.ActualRiemannTimeSymbol
noncomputable section
open Filter Topology MeasureTheory Set
namespace XuGap
theorem actualRiemannSymbol_tendsto (f:TimeTest) (p:FourMomentum):
    Tendsto (fun n=>actualFiniteTimeSymbol (actualRiemannNumber n) (actualRiemannCoeff f n)
      (actualRiemannTime n) p) atTop (𝓝 (timeFreq f p.1)):=by
  let g:=fun t:ℝ=>f t*timePhase p.1 t
  have hg:Integrable g:=by
    simpa only [g,mul_comm] using f.integrable.bdd_mul' (timePhase_cont p.1).aestronglyMeasurable
      (Eventually.of_forall fun t=> (timePhase_norm p.1 t).le)
  have hK:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hI:=intervalIntegral_tendsto_integral hg (tendsto_neg_atTop_atBot.comp hK) hK
  have hE:Tendsto (fun n:ℕ=>(2 * |p.1| /((n:ℝ)+1))*(∫ t,‖f t‖)) atTop (𝓝 0):=by
    have h:=tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_zero,zero_mul,div_eq_mul_inv,one_mul,mul_assoc] using
      (h.const_mul (2 * |p.1|)).mul_const (∫ t,‖f t‖)
  have hD:Tendsto (fun n=>actualFiniteTimeSymbol (actualRiemannNumber n) (actualRiemannCoeff f n)
      (actualRiemannTime n) p-∫ t in -((n:ℝ)+1)..((n:ℝ)+1),g t) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>actualRiemannSymbol_error f n p) hE
  simpa only [Function.comp_apply,sub_add_cancel,zero_add,timeFreq,g] using hD.add hI
#print axioms XuGap.actualRiemannSymbol_tendsto
end XuGap
