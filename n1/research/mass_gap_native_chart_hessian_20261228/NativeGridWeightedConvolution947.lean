import XuGap.NativeGridMollifierError947
namespace XuGap.NativeGridWeightedConvolution947
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
open XuGap.NativeGridCells947 XuGap.NativeGridShift947 XuGap.NativeGridPeriodicLp947
open XuGap.NativeGridTranslation947 XuGap.NativeGridMultiShift947 XuGap.NativeGridMollifierError947
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
set_option linter.unusedSectionVars false

/-- Finite measure Cauchy-Schwarz, including the zero-mass case. -/
theorem finiteMeasure_integral_sq {X:Type*} [MeasurableSpace X] (μ:Measure X)
    [IsFiniteMeasure μ] (f:X→ℝ) (hf:MemLp f 2 μ) :
    (∫ x,f x ∂μ)^2≤μ.real univ * ∫ x,(f x)^2 ∂μ := by
  have hi:=hf.integrable (by norm_num)
  have hs : Integrable (fun x=>(f x)^2) μ := by
    convert hf.integrable_norm_pow (by norm_num) using 1
    funext x; simp [Real.norm_eq_abs,sq_abs]
  let m:=μ.real univ
  by_cases hm:m=0
  · have hz : μ univ=0:= by
      have hzero : (μ univ).toReal=0:=hm
      exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (measure_ne_top μ _)
    have hμ:μ=0:=Measure.measure_univ_eq_zero.mp hz
    subst μ
    simp
  · have hm' : 0 < m :=lt_of_le_of_ne (ENNReal.toReal_nonneg) (Ne.symm hm)
    let a:ℝ := (∫ x,f x ∂μ)/m
    have hvar:0≤∫ x,(f x-a)^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
    have he (x:X):(f x-a)^2=(f x)^2-(2*a)*f x+a^2:=by ring
    simp_rw [he] at hvar
    change 0≤∫ x,((fun x=>(f x)^2)-(fun x=>(2*a)*f x)) x+(fun _=>a^2) x ∂μ at hvar
    rw [integral_add (hs.sub (hi.const_mul _)) (integrable_const _)] at hvar
    change 0≤(∫ x,(f x)^2-2*a*f x ∂μ)+(∫ x,a^2 ∂μ) at hvar
    rw [integral_sub hs (hi.const_mul _),integral_const_mul,integral_const,smul_eq_mul] at hvar
    change 0≤(∫ x,(f x)^2 ∂μ)-(2*a)*(∫ x,f x ∂μ)+m*a^2 at hvar
    have ha : m*a=(∫ x,f x ∂μ):=by unfold a; field_simp [hm]
    change (∫ x,f x ∂μ)^2 ≤ m * (∫ x,(f x)^2 ∂μ)
    rw [←ha] at hvar ⊢
    nlinarith only [mul_nonneg hm'.le hvar]

def kernelNormMeasure (k:Position→ℝ) : Measure Position :=
  volume.withDensity (fun x=>ENNReal.ofReal (k x))

theorem kernelNormMeasure_mass (k:Position→ℝ) (_hk:Measurable k) (hki:Integrable k volume)
    (h0:∀ x,0≤k x) : kernelNormMeasure k univ=ENNReal.ofReal (∫ x,k x) := by
  unfold kernelNormMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal hki (Filter.Eventually.of_forall h0)).symm

theorem kernelNormMeasure_finite (k:Position→ℝ) (hk:Measurable k) (hki:Integrable k volume)
    (h0:∀ x,0≤k x) : IsFiniteMeasure (kernelNormMeasure k) :=
  ⟨by rw [kernelNormMeasure_mass k hk hki h0]; exact ENNReal.ofReal_lt_top⟩

/-- Actual finite-weight mean bound, using the native periodic chart
extension and the exact product probability on its unit cube. -/
theorem weighted_step_L2 (n:ℕ) (hn:0<n) (v:Site n→E)
    (k:Position→ℝ) (hk:Measurable k) (hki:Integrable k volume) (h0:∀ w,0≤k w) :
    (∫ x,(∫ w,k w * ‖periodicStep n hn v (x-w)‖)^2 ∂unitMeasure) ≤
      (∫ w,k w)^2 * ∫ x,‖periodicStep n hn v x‖^2 ∂unitMeasure := by
  let μ:=kernelNormMeasure k
  letI : IsFiniteMeasure μ:=kernelNormMeasure_finite k hk hki h0
  letI := unitMeasure_probability
  let m:=∫ w,k w
  have hm : 0 ≤ m :=integral_nonneg h0
  have hμ : μ.real univ=m:=by
    change (μ univ).toReal=m
    rw [show μ univ=ENNReal.ofReal m from kernelNormMeasure_mass k hk hki h0]
    exact ENNReal.toReal_ofReal hm
  have hM (x:Position) : (∫ w,k w*‖periodicStep n hn v (x-w)‖)=
      ∫ w,‖periodicStep n hn v (x-w)‖ ∂μ := by
    unfold μ kernelNormMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hk.ennreal_ofReal (Filter.Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
    simp_rw [ENNReal.toReal_ofReal (h0 _),smul_eq_mul]
  let F (z:Position×Position):ℝ:=‖periodicStep n hn v (z.1-z.2)‖
  have hFm : Measurable F:=((periodicStep_measurable n hn v).comp (measurable_fst.sub measurable_snd)).norm
  let B:=∑ j:Site n,‖v j‖
  have hB : 0 ≤ B :=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have hFb (z:Position×Position):‖F z‖≤B:=by
    unfold F
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact periodicStep_bound n hn v _
  have hF2 : Integrable (fun z=>F z^2) (unitMeasure.prod μ) := by
    apply MemLp.integrable (q:=1) (by norm_num)
    apply MemLp.of_bound (hFm.pow_const 2).aestronglyMeasurable (B^2)
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h:=pow_le_pow_left₀ (norm_nonneg (F z)) (hFb z) 2
    simpa [Real.norm_of_nonneg (norm_nonneg (periodicStep n hn v _)),F] using h
  have hp (x:Position) : (∫ w,F (x,w) ∂μ)^2 ≤ m * (∫ w,F (x,w)^2 ∂μ):=by
    have hL : MemLp (fun w=>F (x,w)) 2 μ:=MemLp.of_bound (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
      (Filter.Eventually.of_forall (fun w=>hFb (x,w)))
    simpa only [hμ] using finiteMeasure_integral_sq μ (fun w=>F (x,w)) hL
  have hswap : (∫ x,∫ w,F (x,w)^2∂μ∂unitMeasure)=
      ∫ w,∫ x,F (x,w)^2∂unitMeasure∂μ:=by
    rw [←integral_prod _ hF2,integral_prod_symm _ hF2]
  have hF1 : Integrable F (unitMeasure.prod μ):=
    (MemLp.of_bound hFm.aestronglyMeasurable B (Filter.Eventually.of_forall hFb) : MemLp F 1 _).integrable (by norm_num)
  have hI : Integrable (fun x=>(∫ w,F (x,w)∂μ)^2) unitMeasure := by
    apply MemLp.integrable (q:=1) (by norm_num)
    have hms:=hF1.aestronglyMeasurable.integral_prod_right'
    have hs : AEStronglyMeasurable (fun x=>(∫ w,F (x,w)∂μ)^2) unitMeasure := by
      simpa only [pow_two] using hms.mul hms
    apply MemLp.of_bound hs ((m*B)^2)
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh := norm_integral_le_of_norm_le_const (μ:=μ) (C:=B) (f:=fun w=>F (x,w))
      (Filter.Eventually.of_forall (fun w=>hFb (x,w)))
    rw [hμ] at hh
    have h := pow_le_pow_left₀ (norm_nonneg _) hh 2
    simpa [Real.norm_eq_abs,sq_abs,mul_comm] using h
  have hI2 : Integrable (fun x=>m * (∫ w,F (x,w)^2∂μ)) unitMeasure := hF2.integral_prod_left.const_mul m
  simp_rw [hM]
  change (∫ x,(∫ w,F (x,w)∂μ)^2∂unitMeasure)≤_
  apply (integral_mono hI hI2 hp).trans
  rw [integral_const_mul,hswap]
  have hInv (w:Position) : (∫ x,F (x,w)^2∂unitMeasure)=∫ x,‖periodicStep n hn v x‖^2∂unitMeasure := by
    let f (x:Position):ℝ:=‖periodicStep n hn v x‖^2
    have hp' (i:Fin 4) (x:Position):f (shiftCoord i 1 x)=f x:=by
      unfold f
      rw [periodicStep_unit_period]
    have hh := periodic_prefix_integral f (((periodicStep_measurable n hn v).norm).pow_const 2) (B^2)
      (fun x=>by unfold f; rw [Real.norm_of_nonneg (sq_nonneg _)]; gcongr; exact periodicStep_bound n hn v _) hp' (-w) 4 (by norm_num)
    simp_rw [shiftPrefix_four] at hh
    simpa [F,f,sub_eq_add_neg] using hh
  simp_rw [hInv]
  rw [integral_const,smul_eq_mul,hμ]
  apply le_of_eq
  unfold m
  ring

end
end XuGap.NativeGridWeightedConvolution947
#print axioms XuGap.NativeGridWeightedConvolution947.finiteMeasure_integral_sq

#print axioms XuGap.NativeGridWeightedConvolution947.kernelNormMeasure_mass
#print axioms XuGap.NativeGridWeightedConvolution947.kernelNormMeasure_finite
#print axioms XuGap.NativeGridWeightedConvolution947.weighted_step_L2
