import XuGap.ActualPointTimeBlocks
import XuGap.ActualPhysicalPointSample
noncomputable section
open MeasureTheory Real Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (i:ι) (f:TimeTest)
theorem actualPointTime_block_uniform_decay (N:ℕ):
    ∃ C:ℝ,0≤C∧∀ y:Spatial,∀ j k:ℕ,
      (1+|(j:ℝ)-k|)^N*‖actualPointTimeBlock (X.fields.form i) f y j k‖≤
        C*(1+(j:ℝ)+k)^(fieldDegree (X.fields.form i)):=by
  let F:=X.fields.form i
  let C:=9^N*weightIntegral (volume:Measure ℝ)*blockTest volume (1:ℝ) N f
  have hC:0≤C:=by
    unfold C
    exact mul_nonneg (mul_nonneg (by positivity) (weightIntegral_nonneg (volume:Measure ℝ))) (apply_nonneg _ _)
  refine ⟨C*fieldConstant F*3^(fieldDegree F),by have := fieldConstant_nonneg F; positivity,fun y j k=>?_⟩
  have h:=actualWindowTime_schwartz S (1/2) (by norm_num) (2*j) (2*k)
    (physicalPoint F (2+(j:ℝ)+k) (spaceVector y)) f N
  change (1+|((2*j:ℕ):ℝ)-((2*k:ℕ):ℝ)|)^N*‖actualPointTimeBlock F f y j k‖≤_ at h
  have hab:|(j:ℝ)-k|≤|((2*j:ℕ):ℝ)-((2*k:ℕ):ℝ)|:=by
    push_cast
    rw [←mul_sub,mul_comm,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    nlinarith [abs_nonneg ((j:ℝ)-k)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith only [hab]) _) (norm_nonneg _)).trans (h.trans ?_)
  have hP:=physicalPoint_bound F (show 0≤2+(j:ℝ)+k by positivity) (spaceVector y)
  have hPow : (1+(2+(j:ℝ)+k))^(fieldDegree F)≤(3*(1+(j:ℝ)+k))^(fieldDegree F):=by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k]
  refine (mul_le_mul_of_nonneg_left (hP.trans (mul_le_mul_of_nonneg_left hPow (fieldConstant_nonneg F))) hC).trans_eq ?_
  rw [mul_pow]
  unfold C F
  ring
theorem actualPointTime_block_uniform_rows (p:ℕ):
    ∃ C:ℝ,∃ m:ℕ,0≤C∧∀ y:Spatial,∀ j k:ℕ,
      (1+(j:ℝ))^p*‖actualPointTimeBlock (X.fields.form i) f y j k‖≤C*(1+(k:ℝ))^m:=by
  let F:=X.fields.form i
  let d:=fieldDegree F
  obtain ⟨C,hC,h⟩:=actualPointTime_block_uniform_decay X i f (p+d)
  refine ⟨C*2^d,p+d,by positivity,fun y j k=>?_⟩
  let w:=1+|(j:ℝ)-k|
  have hw:0<w:=by unfold w; positivity
  have h0:1+(j:ℝ)≤(1+(k:ℝ))*w:=by
    unfold w
    nlinarith [le_abs_self ((j:ℝ)-k),abs_nonneg ((j:ℝ)-k),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (abs_nonneg ((j:ℝ)-k))]
  have h1:1+(j:ℝ)+k≤2*((1+(k:ℝ))*w):=by
    unfold w at *
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (abs_nonneg ((j:ℝ)-k)),abs_nonneg ((j:ℝ)-k)]
  have hnorm:‖actualPointTimeBlock F f y j k‖≤C*(1+(j:ℝ)+k)^d/w^(p+d):=by
    rw [le_div_iff₀ (by positivity)]
    simpa only [mul_comm] using h y j k
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h0 p)
    (hnorm.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 d) hC) (by positivity)))
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,mul_pow,mul_pow,pow_add,pow_add]
  field_simp
  ring
theorem actualPointTime_block_cont (j k:ℕ):
    Continuous (fun y:Spatial=>actualPointTimeBlock (X.fields.form i) f y j k):=by
  apply continuous_iff_continuousAt.mpr
  intro y
  unfold actualPointTimeBlock
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t=>‖f t‖*(fieldConstant (X.fields.form i)*(1+(2+(j:ℝ)+k))^(fieldDegree (X.fields.form i))))
  · exact Eventually.of_forall fun z=>(actualPointTime_integrable (X.fields.form i) f z j k).aestronglyMeasurable
  · filter_upwards with z
    filter_upwards with t
    rw [norm_smul (f t) (actualPointTimeIntegrand (X.fields.form i) z j k t)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold actualPointTimeIntegrand
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (actualWindowWave_contract _ _ _ _)).trans ?_)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (actualWindowWave_contract _ _ _ _)).trans
      (physicalPoint_bound (X.fields.form i) (by positivity) _))
  · exact f.integrable.norm.mul_const _
  · filter_upwards with t
    exact (((continuous_const.mul ((actualPhysicalPoint_cont X i (show 0≤2+(j:ℝ)+k by positivity)).comp spaceVector.continuous)).mul
      continuous_const).const_smul _).tendsto y
#print axioms XuGap.actualPointTime_block_uniform_decay
#print axioms XuGap.actualPointTime_block_uniform_rows
#print axioms XuGap.actualPointTime_block_cont
end XuGap
