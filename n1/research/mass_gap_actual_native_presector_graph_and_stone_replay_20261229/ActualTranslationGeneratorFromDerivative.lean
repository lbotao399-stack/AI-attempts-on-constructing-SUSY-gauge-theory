import XuGap.FourGenerators
noncomputable section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H)
theorem actualCutTranslationSlope (j:Fin 4) (e:ℝ) (v:H) {t:ℝ} (ht:t≠0):
    S.cut e (t⁻¹ • (S.U (t • coordinateAxis j) v-v))=
      S.read (fun p=>phaseSlope t (component j p)*momentumSymbol j e p) v:=by
  let u:=t • coordinateAxis j
  let f:FourMomentum→ℂ:=fun p=>((t:ℂ)⁻¹*(translationWave u p-1))
  have h1:BoundedSymbol (fun _:FourMomentum=>(1:ℂ)):=⟨measurable_const,1,fun _=>norm_one.le⟩
  have ha:BoundedSymbol (fun p=>translationWave u p-1):=(translationWave_bounded u).diff h1
  have hf:BoundedSymbol f:=
    (show BoundedSymbol (fun _:FourMomentum=>(t:ℂ)⁻¹) from
      ⟨measurable_const,‖(t:ℂ)⁻¹‖,fun _=>le_rfl⟩).product ha
  have hm:=momentum_bounded j e
  have hp:=phaseSlope_bounded t j
  have hread:S.read f v=t⁻¹ • (S.U u v-v):=by
    unfold f
    rw [S.scale _ ha,S.sub (translationWave_bounded _) h1,S.one,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]
    rw [←Complex.ofReal_inv,Complex.coe_smul]
    rfl
  change S.cut e (t⁻¹ • (S.U u v-v))=_
  rw [←hread,←ContinuousLinearMap.mul_apply]
  change (S.read (energySymbol e)*S.read f) v=_
  rw [←S.mul (energySymbol_bounded _) hf]
  apply congrArg (fun A:H→L[ℂ]H=>A v)
  apply S.congr ((energySymbol_bounded _).product hf) (hp.product hm)
  intro p hfuture
  by_cases he:p.1≤e
  · simp [energySymbol,momentumSymbol,he,hfuture,f,u,axis_wave,phaseSlope_mul ht]
  · simp [energySymbol,momentumSymbol,he,f]
/-- Native physical Stone derivatives on the original common smooth domain
identify precisely the formal all-cut generator, not a second Hamiltonian. -/
theorem actualTranslationGenerator_of_derivative (j:Fin 4)
    (G:Module.End ℂ S.resolution.smooth)
    (h:∀ v:S.resolution.smooth,HasDerivAt (fun t:ℝ=>S.U (t • coordinateAxis j) v)
      (Complex.I • (G v:H)) 0):IsTranslationGenerator S j G:=by
  intro e he v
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
    (hi.product hm) hDom (fun p=>(phaseSlope_limit (component j p)).mul_const (M p)) (v:H)
  rw [S.scale _ hm,ContinuousLinearMap.smul_apply] at hs
  have hd: Tendsto (fun t:ℝ=>S.cut e (t⁻¹ • (S.U (t • coordinateAxis j) v-(v:H)))) (𝓝[≠] 0)
      (𝓝 (Complex.I • S.cut e (G v:H))) :=by
    have hh:=(S.cut e).continuous.continuousAt.tendsto.comp (h v).tendsto_slope_zero
    simpa only [zero_add,zero_smul,S.U_zero,map_smul] using hh
  have hd':Tendsto (fun t:ℝ=>S.read (fun p=>phaseSlope t (component j p)*M p) v) (𝓝[≠] 0)
      (𝓝 (Complex.I • S.cut e (G v:H))) :=by
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actualCutTranslationSlope S j e v (show t≠0 from ht)
  exact smul_right_injective _ Complex.I_ne_zero (tendsto_nhds_unique hd' hs)
#print axioms XuGap.actualCutTranslationSlope
#print axioms XuGap.actualTranslationGenerator_of_derivative
end XuGap
