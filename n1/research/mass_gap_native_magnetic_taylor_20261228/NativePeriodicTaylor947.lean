import XuGap.NativeSmoothTaylorIntegral947
import XuGap.NativeGridMollifierError947
namespace XuGap.NativePeriodicTaylor947
noncomputable section
open Set MeasureTheory intervalIntegral
open scoped BigOperators ENNReal
open XuGap.NativeGridCells947 XuGap.NativeGridHaar947 XuGap.NativeGridMultiShift947 XuGap.NativeGridShift947
open XuGap.NativeGridMollifierError947 XuGap.NativeSmoothTaylorIntegral947
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

theorem fderiv_translate_period {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f:Position→F) (hf:Differentiable ℝ f) (a:Position)
    (hper:∀ x,f (x+a)=f x) : ∀ x,fderiv ℝ f (x+a)=fderiv ℝ f x := by
  intro x
  have h := ((hf (x+a)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)).fderiv
  have he : f ∘ (fun y:Position=>y+a)=f:=funext hper
  change fderiv ℝ (f ∘ (fun y:Position=>y+a)) x = (fderiv ℝ f (x+a)).comp (ContinuousLinearMap.id ℝ Position) at h
  rw [he,ContinuousLinearMap.comp_id] at h
  exact h.symm

theorem shiftCoord_add_eq (i:Fin 4) (x:Position) :
    shiftCoord i 1 x=x+(Pi.single i 1:Position):=by
  funext j
  by_cases h:j=i
  · subst j
    simp [shiftCoord]
  · simp [shiftCoord,Pi.single_eq_of_ne h,h]

theorem hessian_periodic (f:Position→E) (hf:ContDiff ℝ 2 f)
    (hper:∀ i x,f (shiftCoord i 1 x)=f x) :
    ∀ i x,fderiv ℝ (fderiv ℝ f) (shiftCoord i 1 x)=fderiv ℝ (fderiv ℝ f) x := by
  intro i x
  have h0 (z:Position):f (z+(Pi.single i 1:Position))=f z:=by rw [←shiftCoord_add_eq]; exact hper i z
  have h1:=fderiv_translate_period f (hf.differentiable (by norm_num)) _ h0
  have h2:=fderiv_translate_period (fderiv ℝ f)
    ((hf.fderiv_right (by norm_num : 1+1≤(2:WithTop ℕ∞))).differentiable (by norm_num)) _ h1
  rw [shiftCoord_add_eq]
  exact h2 x

theorem intervalMeasure_taylor (f:Position→E) (hf:ContDiff ℝ 2 f) (x v:Position) :
    f (x+v)-f x-fderiv ℝ f x v=
      ∫ t,(1-t)•fderiv ℝ (fderiv ℝ f) (x+t•v) v v ∂intervalMeasure := by
  rw [smooth_taylor_integral f hf]
  unfold intervalMeasure
  rw [Measure.restrict_congr_set (Ico_ae_eq_Ioc : Ico (0:ℝ) 1 =ᵐ[volume] Ioc 0 1),intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]

/-- Exact integrated Taylor error for the actual periodic native
chart representation. Translation invariance is used only on this
periodic scalar Hessian norm, not a globally trivialized magnetic row. -/
theorem periodic_taylor_L2 (f:Position→E) (hf:ContDiff ℝ 2 f)
    (hper:∀ i x,f (shiftCoord i 1 x)=f x) (C:ℝ) (_hC:0≤C)
    (hb:∀ x,‖fderiv ℝ (fderiv ℝ f) x‖≤C) (v:Position) :
    (∫ x,‖f (x+v)-f x-fderiv ℝ f x v‖^2∂unitMeasure)≤
      ‖v‖^4*∫ x,‖fderiv ℝ (fderiv ℝ f) x‖^2∂unitMeasure := by
  letI := XuGap.MagneticNeutralRectangle947.interval_probability
  letI := unitMeasure_probability
  let H (x:Position) := ‖fderiv ℝ (fderiv ℝ f) x‖^2
  have hHc : Continuous H := ((((hf.fderiv_right (by norm_num : 1+1≤(2:WithTop ℕ∞))).fderiv_right
    (by norm_num : 0+1≤(1:WithTop ℕ∞))).continuous).norm).pow 2
  have hHb (x:Position):‖H x‖≤C^2:=by
    unfold H
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)) (hb x) 2
  let F (z:Position×ℝ):ℝ:=‖v‖^4 * H (z.1+z.2•v)
  have hFc : Continuous F:=continuous_const.mul (hHc.comp (continuous_fst.add (continuous_snd.smul continuous_const)))
  have hFb (z:Position×ℝ):‖F z‖≤‖v‖^4*C^2:=by
    unfold F
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0≤‖v‖^4)]
    exact mul_le_mul_of_nonneg_left (hHb _) (by positivity)
  have hFI : Integrable F (unitMeasure.prod intervalMeasure):=
    (MemLp.of_bound hFc.aestronglyMeasurable _ (Filter.Eventually.of_forall hFb):MemLp F 1 _).integrable (by norm_num)
  have hpt (x:Position): ‖f (x+v)-f x-fderiv ℝ f x v‖^2≤∫ t,F (x,t)∂intervalMeasure := by
    rw [intervalMeasure_taylor f hf]
    let G (t:ℝ):E:=(1-t)•fderiv ℝ (fderiv ℝ f) (x+t•v) v v
    have hGc : Continuous G:=by
      unfold G
      exact (continuous_const.sub continuous_id).smul (((((hf.fderiv_right (by norm_num : 1+1≤(2:WithTop ℕ∞))).fderiv_right
        (by norm_num : 0+1≤(1:WithTop ℕ∞))).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const).clm_apply continuous_const)
    have hGa (t:ℝ) (ht:t∈Ico (0:ℝ) 1):‖G t‖≤‖fderiv ℝ (fderiv ℝ f) (x+t•v)‖*‖v‖^2:=by
      unfold G
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [ht.2] : 0≤1-t)]
      have h1:1-t≤1:=by linarith [ht.1]
      have h2:=(((fderiv ℝ (fderiv ℝ f) (x+t•v)) v).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) (x+t•v)).le_opNorm v) (norm_nonneg _))
      calc
        _≤1*(‖fderiv ℝ (fderiv ℝ f) (x+t•v)‖*‖v‖*‖v‖):=
          mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
        _=_:=by ring
    have hAE : ∀ᵐ t∂intervalMeasure,t∈Ico (0:ℝ) 1 :=ae_restrict_mem measurableSet_Ico
    have hGL : MemLp G 2 intervalMeasure:=by
      apply MemLp.of_bound hGc.aestronglyMeasurable (C*‖v‖^2)
      filter_upwards [hAE] with t ht
      exact (hGa t ht).trans (mul_le_mul_of_nonneg_right (hb _) (sq_nonneg _))
    apply (probability_norm_integral_sq intervalMeasure G hGL).trans
    have hFx : Integrable (fun t=>F (x,t)) intervalMeasure :=
      (MemLp.of_bound (hFc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable _ (Filter.Eventually.of_forall (fun t=>hFb (x,t))) : MemLp _ 1 _).integrable (by norm_num)
    apply integral_mono_ae (hGL.integrable_norm_pow (by norm_num)) hFx
    filter_upwards [hAE] with t ht
    have hh:=pow_le_pow_left₀ (norm_nonneg (G t)) (hGa t ht) 2
    unfold F H
    calc
      _≤_:=hh
      _=_:=by ring
  have hswap : (∫ x,∫ t,F (x,t)∂intervalMeasure∂unitMeasure)=
      ∫ t,∫ x,F (x,t)∂unitMeasure∂intervalMeasure:=by
    rw [←integral_prod _ hFI,integral_prod_symm _ hFI]
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _=>sq_nonneg _)) hFI.integral_prod_left
    (Filter.Eventually.of_forall hpt)).trans
  rw [hswap]
  have hinv (t:ℝ): (∫ x,F (x,t)∂unitMeasure)=‖v‖^4 *∫ x,H x∂unitMeasure := by
    unfold F
    rw [MeasureTheory.integral_const_mul]
    have hp (i:Fin 4) (x:Position):H (shiftCoord i 1 x)=H x:=by unfold H; rw [hessian_periodic f hf hper]
    have hh:=periodic_prefix_integral H hHc.measurable (C^2) hHb hp (t•v) 4 (by norm_num)
    simp_rw [shiftPrefix_four] at hh
    exact congrArg (fun q=>‖v‖^4*q) hh
  simp_rw [hinv]
  simp [H]

end
end XuGap.NativePeriodicTaylor947
#print axioms XuGap.NativePeriodicTaylor947.fderiv_translate_period
#print axioms XuGap.NativePeriodicTaylor947.shiftCoord_add_eq
#print axioms XuGap.NativePeriodicTaylor947.hessian_periodic
#print axioms XuGap.NativePeriodicTaylor947.intervalMeasure_taylor
#print axioms XuGap.NativePeriodicTaylor947.periodic_taylor_L2
