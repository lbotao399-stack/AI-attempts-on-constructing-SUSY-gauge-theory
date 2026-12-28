import XuGap.ActualBoostPointTimeCovariance
import XuGap.ActualTimeOddRefinedLimit
import XuGap.ActualPointTimeShift
noncomputable section
open MeasureTheory Real Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (i j:ι) (a:L) (τ:ℝ) (ha:X.action.momentum a=rapidityMap actualLongitudinalAxis τ)
 (c:ℂ)
 (hEigen:∀ x u v,(X.fields.form i).read x u v=c*(X.fields.form j).read (X.action.position a x)
    (X.action.transform a u) (X.action.transform a v))
 (b:ContDiffBump (0:ℝ))
def actualBoostTimePoint (E:ℝ) (y:Spatial):H→L[ℂ] H:=
  timeAverage b (actualTimeBand S E (actualBoostTimeAxis τ))
    (physicalPoint (X.fields.form i) E ((X.action.position a).symm (spaceVector y)))
theorem actualBoostTimePoint_cont {E:ℝ} (hE:0≤E):
    Continuous (actualBoostTimePoint X i a τ b E):=by
  unfold actualBoostTimePoint
  exact (timeAverage b (actualTimeBand S E (actualBoostTimeAxis τ))).continuous.comp
    ((actualPhysicalPoint_cont X i hE).comp
      ((X.action.position a).symm.toLinearMap.continuous_of_finiteDimensional.comp spaceVector.continuous))
theorem actualBoostTimePoint_bound (E:ℝ) (y:Spatial):
    ‖actualBoostTimePoint X i a τ b E y‖≤
      ‖timeAverage b (actualTimeBand S E (actualBoostTimeAxis τ))‖*‖physicalPoint (X.fields.form i) E 0‖:=by
  unfold actualBoostTimePoint
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [actualPhysicalPoint_transport X i E _]
  exact S.transport_bound _ _
include ha hEigen in
theorem actualBoostTimePoint_box {E s L₀:ℝ} (hE:0<E) (hs:0<s) (hLs:0<L₀)
    (hτ:τ=E*s) (hsmall:τ≤1)
    (g:Spatial→ℂ) (hg:Integrable g)
    (K₀:ℝ) (hK:0≤K₀)
    (hRefined:∀ v:H,
      ‖∫ y,g y • (actualSpatialOdd S ((actualPointTimeMap (X.fields.form j) (timeDilate (timeBump b) 2) 0).linear S.resolution)
            y (actualCropCore (E:=L₀/s) (div_pos hLs hs) (-(E*L₀)) (E*L₀) (-(E*L₀)) (E*L₀) S v):H)‖^2≤K₀*‖v‖^2):
    ‖∫ y,g y • actualBoostTimePoint X i a τ b (E*L₀) y‖≤‖c‖*√K₀:=by
  let F:=actualBoostTimePoint X i a τ b (E*L₀)
  let T:=timeDilate (timeBump b) 2
  let A:=(actualPointTimeMap (X.fields.form j) T 0).linear S.resolution
  let P:=actualCropCore (E:=L₀/s) (div_pos hLs hs) (-(E*L₀)) (E*L₀) (-(E*L₀)) (E*L₀) S
  let B:=∫ y,g y • F y
  have hf:Function.support ⇑T⊆closedBall (0:ℝ) (b.rOut/2):=by unfold T;simpa using timeBump_support b 1
  have hReg:ActualSeminormRegular S A:=by
    intro p
    obtain ⟨C,m,hC,h⟩:=actualPointTime_block_uniform_rows X j T p
    exact ⟨m+2,2*C,by positivity,fun v=>
      actualBlockMap_uniform_pBound S.resolution _ (actualPointTime_block_left _ _ _)
          (actualPointTime_block_rows _ _ _) p C m hC (h 0) v⟩
  have hF:Integrable (fun y=>g y • F y):=
    spatial_smear_integrable hg (actualBoostTimePoint_cont X i a τ b (mul_nonneg hE.le hLs.le))
      (actualBoostTimePoint_bound X i a τ b _)
  have hCrop (v:H):P ((X.action.transform a ((S.input (E*L₀)).includeBand v):S.resolution.smooth):H)=
      X.action.transform a ((S.input (E*L₀)).includeBand v):=by
    apply Subtype.ext
    rw [actualCropCore_value]
    have ha':X.action.momentum a=rapidityMap actualLongitudinalAxis (E*s):=by rwa [←hτ]
    exact actualBoostedCrop_input X.action hE hs hLs.le (hτ ▸ hsmall) a ha' v
  have hGram (u v:H):‖⟪u,B v⟫_ℂ‖≤‖c‖*√K₀*‖u‖*‖v‖:=by
    let U:=X.action.transform a ((S.input (E*L₀)).includeBand u)
    let V:=X.action.transform a ((S.input (E*L₀)).includeBand v)
    have hU:‖(U:H)‖≤‖u‖:=(X.action.motion a).W.norm_map _ |>.trans_le ((S.cut_band _).apply _)
    have hV:‖(V:H)‖≤‖v‖:=(X.action.motion a).W.norm_map _ |>.trans_le ((S.cut_band _).apply _)
    have hv (y:Spatial):actualSpatialOdd S A y V=(actualPointTimeMap (X.fields.form j) T y).linear S.resolution V:=by
      unfold actualSpatialOdd A
      rw [actualPointTime_spatialShift X j T hf y]
    have hBound:= (ActualUniformSeminormRegular.shift S (ActualUniformSeminormRegular.constant S A hReg)
      (spaceVector:Spatial→Momentum)).norm S
    obtain ⟨m,M,hM,h⟩:=hBound
    have hI:Integrable (fun y:Spatial=>g y • (actualSpatialOdd S A y V:H)):=
      spatial_smear_integrable hg ((ActualSeminormRegular.shift_cont S hReg V).comp spaceVector.continuous)
        (h · V)
    have hG:⟪u,B v⟫_ℂ=c*⟪(U:H),(∫ y,g y • (actualSpatialOdd S A y V:H))⟫_ℂ:=by
      unfold B
      have hFV:Integrable (fun y:Spatial=>(g y • F y) v):=(ContinuousLinearMap.apply ℂ H v).integrable_comp hF
      rw [ContinuousLinearMap.integral_apply hF,←integral_inner hFV,
        ←integral_inner hI,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      rw [ContinuousLinearMap.smul_apply,inner_smul_right,inner_smul_right,hv]
      unfold F
      rw [actualBoostTimePoint,actualBoostPoint_time_matrix X i j a τ ha c hEigen _ (mul_nonneg hE.le hLs.le) b y u v]
      change _*(c*⟪(U:H),((actualPointTimeMap (X.fields.form j) T y).linear S.resolution V:H)⟫_ℂ)=_
      ring
    rw [hG,norm_mul]
    have hsq:=hRefined (V:H)
    change ‖∫ y,g y • (actualSpatialOdd S A y (P V):H)‖^2≤_ at hsq
    rw [hCrop] at hsq
    have hb:‖∫ y,g y • (actualSpatialOdd S A y V:H)‖≤√K₀*‖(V:H)‖:=by
      apply le_of_sq_le_sq (hsq.trans_eq ?_) (by positivity)
      rw [mul_pow,Real.sq_sqrt hK]
    refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)).trans ?_
    have h' := mul_le_mul hU (hb.trans (mul_le_mul_of_nonneg_left hV (sqrt_nonneg _))) (norm_nonneg _) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left h' (norm_nonneg _)).trans_eq (by ring)
  change ‖B‖≤_
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  by_cases hz:‖B v‖=0
  · rw [hz];positivity
  · have h:=hGram (B v) v
    have hnorm:‖⟪B v,B v⟫_ℂ‖=‖B v‖^2:=by rw [inner_self_eq_norm_sq_to_K];simp
    rw [hnorm] at h
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    calc
      ‖B v‖*‖B v‖=‖B v‖^2:=by ring
      _≤_:=h.trans_eq (by ring)
#print axioms XuGap.actualBoostTimePoint_cont
#print axioms XuGap.actualBoostTimePoint_bound
#print axioms XuGap.actualBoostTimePoint_box
end XuGap
