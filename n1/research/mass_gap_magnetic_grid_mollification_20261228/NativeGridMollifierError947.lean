import XuGap.NativeGridMollifier947
import XuGap.NativeGridFourShift947
namespace XuGap.NativeGridMollifierError947
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
open XuGap.NativeGridCells947 XuGap.NativeGridShift947 XuGap.NativeGridPeriodicLp947
open XuGap.NativeGridMollifier947 XuGap.NativeGridFourShift947 XuGap.NativeGridTranslation947
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Exact probability Jensen inequality in the Bochner norm, via
variance and the integral triangle inequality. -/
theorem probability_norm_integral_sq {X:Type*} [MeasurableSpace X] (μ:Measure X)
    [IsProbabilityMeasure μ] (f:X→E) (hf:MemLp f 2 μ) :
    ‖∫ x,f x ∂μ‖^2≤∫ x,‖f x‖^2 ∂μ := by
  have hi:=hf.integrable (by norm_num)
  have hs:=hf.integrable_norm_pow (by norm_num)
  let a:=∫ x,‖f x‖ ∂μ
  have ha:0≤a:=integral_nonneg (fun _=>norm_nonneg _)
  have ht : ‖∫ x,f x ∂μ‖^2≤a^2 := by
    have h:=norm_integral_le_integral_norm (μ:=μ) f
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hvar : 0≤∫ x,(‖f x‖-a)^2 ∂μ :=integral_nonneg (fun _=>sq_nonneg _)
  have he (x:X) : (‖f x‖-a)^2=‖f x‖^2-(2*a)*‖f x‖+a^2 := by ring
  simp_rw [he] at hvar
  change 0≤∫ x,((fun x=>‖f x‖^2)-(fun x=>(2*a)*‖f x‖)) x+(fun _=>a^2) x ∂μ at hvar
  rw [integral_add (hs.sub (hi.norm.const_mul _)) (integrable_const _)] at hvar
  change 0≤(∫ x,‖f x‖^2-2*a*‖f x‖ ∂μ)+(∫ x,a^2 ∂μ) at hvar
  rw [integral_sub hs (hi.norm.const_mul _),integral_const_mul,integral_const] at hvar
  simp only [measureReal_univ_eq_one,one_smul] at hvar
  change 0≤(∫ x,‖f x‖^2 ∂μ)-(2*a)*a+a^2 at hvar
  exact ht.trans (by nlinarith only [hvar])

theorem smoothStep_difference_sq (n:ℕ) (hn:0<n) (v:Site n→E) (ell:ℝ) (he:0<ell) (x:Position) :
    ‖smoothStep n hn v ell he x-periodicStep n hn v x‖^2≤
      ∫ w,‖periodicStep n hn v (x+w)-periodicStep n hn v x‖^2 ∂smoothingMeasure ell he := by
  letI := smoothingMeasure_probability ell he
  have hL : MemLp (fun w=>periodicStep n hn v (x+w)) 2 (smoothingMeasure ell he) :=
    MemLp.of_bound ((periodicStep_measurable n hn v).comp (show Continuous (fun w:Position=>x+w) from continuous_const.add continuous_id).measurable).aestronglyMeasurable
      _ (Filter.Eventually.of_forall (fun w=>periodicStep_bound n hn v _))
  have h := probability_norm_integral_sq (smoothingMeasure ell he)
    (fun w=>periodicStep n hn v (x+w)-periodicStep n hn v x) (hL.sub (memLp_const _))
  rw [integral_sub (hL.integrable (by norm_num)) (integrable_const _),integral_const] at h
  simpa [smoothStep] using h

/-- True chart-local smoothing error on the exact physical grid
piecewise constant extension. The smoothing is C² by the convolution
theorem, and the error tends to zero at ell=n^-1/4 under the physical
discrete derivative energy bound. -/
theorem smoothStep_L2_error (n:ℕ) (hn:0<n) (v:Site n→E) (ell:ℝ) (he:0<ell) :
    (∫ x,‖smoothStep n hn v ell he x-periodicStep n hn v x‖^2 ∂unitMeasure)≤
      8*(ell+1/(n:ℝ))^2*(1/(n:ℝ))^2*∑ i:Fin 4,latticeEdgeEnergy n hn i v := by
  letI := smoothingMeasure_probability ell he
  letI := unitMeasure_probability
  let μ:=smoothingMeasure ell he
  let F (z:Position×Position) := ‖periodicStep n hn v (z.1+z.2)-periodicStep n hn v z.1‖^2
  have hF : Integrable F (unitMeasure.prod μ) := by
    apply MemLp.integrable (q:=1) (by norm_num)
    have hm : Measurable F := (((periodicStep_measurable n hn v).comp (measurable_fst.add measurable_snd)).sub
      ((periodicStep_measurable n hn v).comp measurable_fst)).norm.pow_const 2
    apply MemLp.of_bound hm.aestronglyMeasurable ((2*∑ j:Site n,‖v j‖)^2)
    filter_upwards with z
    unfold F
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have h:= (norm_sub_le (periodicStep n hn v (z.1+z.2)) (periodicStep n hn v z.1)).trans
      (add_le_add (periodicStep_bound n hn v _) (periodicStep_bound n hn v _))
    rw [←two_mul] at h
    gcongr
  have hs : MemLp (smoothStep n hn v ell he) 2 unitMeasure := by
    apply MemLp.of_bound (smoothStep_contDiff n hn v ell he).continuous.aestronglyMeasurable _
    filter_upwards with x
    unfold smoothStep
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (fun w=>periodicStep_bound n hn v _))
  have hi := (hs.sub (periodicStep_memLp n hn v 2)).integrable_norm_pow (by norm_num)
  have hL := integral_mono hi hF.integral_prod_left (smoothStep_difference_sq n hn v ell he)
  have hswap : (∫ x,∫ w,F (x,w) ∂μ ∂unitMeasure)=∫ w,∫ x,F (x,w) ∂unitMeasure ∂μ := by
    rw [←integral_prod _ hF,integral_prod_symm _ hF]
  change _≤∫ x,∫ w,F (x,w) ∂μ ∂unitMeasure at hL
  rw [hswap] at hL
  apply hL.trans
  have hAE : ∀ᵐ w ∂μ,(∫ x,F (x,w) ∂unitMeasure)≤
      8*(ell+1/(n:ℝ))^2*(1/(n:ℝ))^2*∑ i:Fin 4,latticeEdgeEnergy n hn i v := by
    filter_upwards [smoothingMeasure_ae_support ell he] with w hw
    apply (four_translation_bound n hn v w hw.1).trans
    have hE : 0≤∑ i:Fin 4,latticeEdgeEnergy n hn i v := Finset.sum_nonneg (fun i _=>latticeEdgeEnergy_nonneg n hn i v)
    gcongr
    exact hw.2
  simpa using integral_mono_ae hF.integral_prod_right (integrable_const _) hAE

end
end XuGap.NativeGridMollifierError947
#print axioms XuGap.NativeGridMollifierError947.probability_norm_integral_sq
#print axioms XuGap.NativeGridMollifierError947.smoothStep_difference_sq
#print axioms XuGap.NativeGridMollifierError947.smoothStep_L2_error
