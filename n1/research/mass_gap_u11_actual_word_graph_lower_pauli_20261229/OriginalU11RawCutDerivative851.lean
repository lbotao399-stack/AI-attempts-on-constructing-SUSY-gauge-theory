import XuGap.ActualTranslationGeneratorFromDerivative
import XuGap.OriginalU11RawFluxPhysical851
namespace XuGap.NativeSchwartz
noncomputable section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H)
theorem originalRawCutDerivative851 (j:Fin 4) (v y:H) (e:ℝ)
    (h:HasDerivAt (fun t:ℝ=>S.U (t • coordinateAxis j) v)
      (Complex.I • y) 0):S.cut e y = S.read (momentumSymbol j e) v:=by
  let M:=momentumSymbol j e
  have hm:=momentum_bounded j e
  have hi:BoundedSymbol (fun _:FourMomentum=>Complex.I):=
    ⟨measurable_const,1,fun _=>by simp⟩
  have hDom (t:ℝ) (p:FourMomentum):
      ‖phaseSlope t (component j p)*M p-Complex.I*M p‖≤3*max e 0:=by
    rw [←sub_mul,norm_mul]
    have hS:‖phaseSlope t (component j p)-Complex.I‖≤3:=by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_I]
      linarith [phaseSlope_le t (component j p)]
    apply mul_le_mul hS _ (norm_nonneg _) (by norm_num)
    unfold M momentumSymbol
    split
    next hp => rw [Complex.norm_real]; exact (component_future j p hp.1).trans (hp.2.trans (le_max_left _ _))
    next => simp
  have hs:=S.strong _ _ (fun t=>(phaseSlope_bounded t j).product hm)
    (hi.product hm) hDom (fun p=>(phaseSlope_limit (component j p)).mul_const (M p)) v
  rw [S.scale _ hm,ContinuousLinearMap.smul_apply] at hs
  have hd: Tendsto (fun t:ℝ=>S.cut e (t⁻¹ • (S.U (t • coordinateAxis j) v-v))) (𝓝[≠] 0)
      (𝓝 (Complex.I • S.cut e y)) :=by
    have hh:=(S.cut e).continuous.continuousAt.tendsto.comp h.tendsto_slope_zero
    simpa only [zero_add,zero_smul,S.U_zero,map_smul] using hh
  have hd':Tendsto (fun t:ℝ=>S.read (fun p=>phaseSlope t (component j p)*M p) v) (𝓝[≠] 0)
      (𝓝 (Complex.I • S.cut e y)) :=by
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actualCutTranslationSlope S j e v (show t≠0 from ht)
  exact smul_right_injective _ Complex.I_ne_zero (tendsto_nhds_unique hd' hs)

#print axioms originalRawCutDerivative851
end
end XuGap.NativeSchwartz
