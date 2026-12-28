import XuGap.ActualPointTimeOnlyRow
import XuGap.ActualOriginalFieldPolyRows
import XuGap.ActualRapidBandMapOfBlocks
import XuGap.RealCutoff
noncomputable section
open MeasureTheory Real Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
open ActualUltraPreHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:PointForm S.resolution.pieces) (f:TimeTest) (y:Spatial)
def actualPointTimeIntegrand (j k:ℕ) (t:ℝ):H→L[ℂ] H:=
  actualWindowWave S (1/2) (2*j) (t • axis 0)*
    physicalPoint F (2+(j:ℝ)+k) (spaceVector y)*
    actualWindowWave S (1/2) (2*k) (-(t • axis 0))
def actualPointTimeBlock (j k:ℕ):H→L[ℂ] H:=∫ t:ℝ,f t • actualPointTimeIntegrand F y j k t
theorem actualPointTime_integrable (j k:ℕ):
    Integrable (fun t:ℝ=>f t • actualPointTimeIntegrand F y j k t):=by
  let D:=physicalPoint F (2+(j:ℝ)+k) (spaceVector y)
  have hc:Continuous (fun t:ℝ=>t • axis 0):=continuous_id.smul continuous_const
  have ht:Continuous (actualPointTimeIntegrand F y j k):=
    (((actualWindowWave_cont S (1/2) (by norm_num) (2*j)).comp hc).mul continuous_const).mul
      ((actualWindowWave_cont S (1/2) (by norm_num) (2*k)).comp hc.neg)
  apply smear_integrable volume f ht (M:=‖D‖)
  intro t
  unfold actualPointTimeIntegrand
  exact (norm_mul_le _ _).trans (by
    have ha:=actualWindowWave_contract S (1/2) (2*j) (t • axis 0)
    have hb:=actualWindowWave_contract S (1/2) (2*k) (-(t • axis 0))
    exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha))
      hb (norm_nonneg _) (norm_nonneg _) |>.trans (by simp [D]))
theorem actualPointTime_integrand_left (j k:ℕ) (t:ℝ):
    S.resolution.band j*actualPointTimeIntegrand F y j k t=actualPointTimeIntegrand F y j k t:=by
  have h:actualEnergyWindow S (1/2) (2*j)=S.resolution.band j:=actualEvenWindow_half_resolution S j
  have hc:=actualSpectralRead_commMove S (slice_bounded j) (((1/2:ℝ)⁻¹) • (t • axis 0))
  have hid:S.resolution.band j*S.resolution.band j=S.resolution.band j:=by
    exact (S.slice_mul j j).trans (if_pos rfl)
  have hh:S.resolution.band j*actualWindowWave S (1/2) (2*j) (t • axis 0)=actualWindowWave S (1/2) (2*j) (t • axis 0):=by
    unfold actualWindowWave
    rw [h,←mul_assoc]
    change Commute (S.resolution.band j) (S.move ((1/2:ℝ)⁻¹ • (t • axis 0))) at hc
    rw [hc.eq,mul_assoc,hid]
  unfold actualPointTimeIntegrand
  rw [←mul_assoc,←mul_assoc,hh]
theorem actualPointTime_block_left (j k:ℕ):
    S.resolution.band j*actualPointTimeBlock F f y j k=actualPointTimeBlock F f y j k:=by
  ext v
  unfold actualPointTimeBlock
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.integral_apply (actualPointTime_integrable F f y j k)]
  have hi:Integrable (fun t:ℝ=>(f t • actualPointTimeIntegrand F y j k t) v):=
    (ContinuousLinearMap.apply ℂ H v).integrable_comp (actualPointTime_integrable F f y j k)
  rw [←(S.resolution.band j).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with t
  simp only [ContinuousLinearMap.smul_apply,map_smul]
  rw [←ContinuousLinearMap.mul_apply,actualPointTime_integrand_left F y]
theorem actualPointTime_block_decay (N:ℕ):
    ∃ C:ℝ,0≤C∧∀ j k:ℕ,(1+|(j:ℝ)-k|)^N*‖actualPointTimeBlock F f y j k‖≤C*(1+(j:ℝ)+k)^(fieldDegree F):=by
  let C:=9^N*weightIntegral (volume:Measure ℝ)*blockTest volume (1:ℝ) N f
  have hC:0≤C:=by
    unfold C
    exact mul_nonneg (mul_nonneg (by positivity) (weightIntegral_nonneg (volume:Measure ℝ))) (apply_nonneg _ _)
  refine ⟨C*fieldConstant F*3^(fieldDegree F),by have := fieldConstant_nonneg F; positivity,fun j k=>?_⟩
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
  unfold C
  ring
theorem actualPointTime_block_rows (p:ℕ):
    ∃ C:ℝ,∃ m:ℕ,0≤C∧∀ j k:ℕ,(1+(j:ℝ))^p*‖actualPointTimeBlock F f y j k‖≤C*(1+(k:ℝ))^m:=by
  let d:=fieldDegree F
  obtain ⟨C,hC,h⟩:=actualPointTime_block_decay F f y (p+d)
  refine ⟨C*2^d,p+d,by positivity,fun j k=>?_⟩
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
    simpa only [mul_comm] using h j k
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h0 p)
    (hnorm.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 d) hC) (by positivity)))
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,mul_pow,mul_pow,pow_add,pow_add]
  field_simp
  ring
def actualPointTimeMap:ActualRapidBandMap S.resolution:=
  actualRapidBandMapOfBlocks S.resolution (actualPointTimeBlock F f y)
    (actualPointTime_block_left F f y) (actualPointTime_block_rows F f y)
#print axioms XuGap.actualPointTime_integrable
#print axioms XuGap.actualPointTime_integrand_left
#print axioms XuGap.actualPointTime_block_left
#print axioms XuGap.actualPointTime_block_decay
#print axioms XuGap.actualPointTime_block_rows
#print axioms XuGap.actualPointTimeMap
end XuGap
