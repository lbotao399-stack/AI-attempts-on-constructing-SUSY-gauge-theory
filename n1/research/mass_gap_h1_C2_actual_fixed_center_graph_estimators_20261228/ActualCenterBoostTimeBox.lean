import XuGap.ActualCenterBoostTimeCovariance
import XuGap.ActualTimeOddRefinedLimit
import XuGap.ActualPointTimeShift
noncomputable section
open MeasureTheory Real Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H}
 (F G:PointForm S.resolution.pieces)
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (A:LorentzAction S L) (a:L) (τ:ℝ) (ha:A.momentum a=rapidityMap actualLongitudinalAxis τ)
 (c:ℂ)
 (hEigen:∀ x u v,F.read x u v=c*G.read (A.position a x) (A.transform a u) (A.transform a v))
 (b:ContDiffBump (0:ℝ))
 (D:Module.End ℂ S.resolution.smooth)
 (hRead:∀ y:Spatial,∀ u v:S.resolution.smooth,
    ⟪(u:H),(actualSpatialOdd S D y v:H)⟫_ℂ=
      ∫ t:ℝ,(b.normed volume t:ℂ)*G.read (t • axis 0+spaceVector y) u v)
 (hReg:ActualSeminormRegular S D)
def actualCenterBoostTimePoint (E:ℝ) (y:Spatial):H→L[ℂ] H:=
  timeAverage b (actualTimeBand S E (actualBoostTimeAxis τ))
    (physicalPoint F E ((A.position a).symm (spaceVector y)))
include hTranslate in
theorem actualCenterBoostTimePoint_cont {E:ℝ} (hE:0≤E):
    Continuous (actualCenterBoostTimePoint F A a τ b E):=by
  unfold actualCenterBoostTimePoint
  exact (timeAverage b (actualTimeBand S E (actualBoostTimeAxis τ))).continuous.comp
    ((actualCenterPoint_cont F hTranslate hE).comp
      ((A.position a).symm.toLinearMap.continuous_of_finiteDimensional.comp spaceVector.continuous))
include hTranslate in
theorem actualCenterBoostTimePoint_bound (E:ℝ) (y:Spatial):
    ‖actualCenterBoostTimePoint F A a τ b E y‖≤
      ‖timeAverage b (actualTimeBand S E (actualBoostTimeAxis τ))‖*‖physicalPoint F E 0‖:=by
  unfold actualCenterBoostTimePoint
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [actualCenterPoint_transport F hTranslate E _]
  exact S.transport_bound _ _
include hTranslate ha hEigen hRead hReg in
theorem actualCenterBoostTimePoint_box {E s L₀:ℝ} (hE:0<E) (hs:0<s) (hLs:0<L₀)
    (hτ:τ=E*s) (hsmall:τ≤1)
    (g:Spatial→ℂ) (hg:Integrable g)
    (K₀:ℝ) (hK:0≤K₀)
    (hRefined:∀ v:H,
      ‖∫ y,g y • (actualSpatialOdd S D
            y (actualCropCore (E:=L₀/s) (div_pos hLs hs) (-(E*L₀)) (E*L₀) (-(E*L₀)) (E*L₀) S v):H)‖^2≤K₀*‖v‖^2):
    ‖∫ y,g y • actualCenterBoostTimePoint F A a τ b (E*L₀) y‖≤‖c‖*√K₀:=by
  let W:=actualCenterBoostTimePoint F A a τ b (E*L₀)
  let P:=actualCropCore (E:=L₀/s) (div_pos hLs hs) (-(E*L₀)) (E*L₀) (-(E*L₀)) (E*L₀) S
  let B:=∫ y,g y • W y
  have hF:Integrable (fun y=>g y • W y):=
    spatial_smear_integrable hg (actualCenterBoostTimePoint_cont F hTranslate A a τ b (mul_nonneg hE.le hLs.le))
      (actualCenterBoostTimePoint_bound F hTranslate A a τ b _)
  have hCrop (v:H):P ((A.transform a ((S.input (E*L₀)).includeBand v):S.resolution.smooth):H)=
      A.transform a ((S.input (E*L₀)).includeBand v):=by
    apply Subtype.ext
    rw [actualCropCore_value]
    have ha':A.momentum a=rapidityMap actualLongitudinalAxis (E*s):=by rwa [←hτ]
    exact actualBoostedCrop_input A hE hs hLs.le (hτ ▸ hsmall) a ha' v
  have hGram (u v:H):‖⟪u,B v⟫_ℂ‖≤‖c‖*√K₀*‖u‖*‖v‖:=by
    let U:=A.transform a ((S.input (E*L₀)).includeBand u)
    let V:=A.transform a ((S.input (E*L₀)).includeBand v)
    have hU:‖(U:H)‖≤‖u‖:=(A.motion a).W.norm_map _ |>.trans_le ((S.cut_band _).apply _)
    have hV:‖(V:H)‖≤‖v‖:=(A.motion a).W.norm_map _ |>.trans_le ((S.cut_band _).apply _)
    have hBound:= (ActualUniformSeminormRegular.shift S (ActualUniformSeminormRegular.constant S D hReg)
      (spaceVector:Spatial→Momentum)).norm S
    obtain ⟨m,M,hM,h⟩:=hBound
    have hI:Integrable (fun y:Spatial=>g y • (actualSpatialOdd S D y V:H)):=
      spatial_smear_integrable hg ((ActualSeminormRegular.shift_cont S hReg V).comp spaceVector.continuous)
        (h · V)
    have hG:⟪u,B v⟫_ℂ=c*⟪(U:H),(∫ y,g y • (actualSpatialOdd S D y V:H))⟫_ℂ:=by
      unfold B
      have hFV:Integrable (fun y:Spatial=>(g y • W y) v):=(ContinuousLinearMap.apply ℂ H v).integrable_comp hF
      rw [ContinuousLinearMap.integral_apply hF,←integral_inner hFV,
        ←integral_inner hI,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      rw [ContinuousLinearMap.smul_apply,inner_smul_right,inner_smul_right]
      unfold W
      rw [actualCenterBoostTimePoint,actualCenterBoostPoint_time_matrix F G hTranslate A a τ ha c hEigen b D hRead _ (mul_nonneg hE.le hLs.le) y u v]
      change _*(c*⟪(U:H),(actualSpatialOdd S D y V:H)⟫_ℂ)=_
      ring
    rw [hG,norm_mul]
    have hsq:=hRefined (V:H)
    change ‖∫ y,g y • (actualSpatialOdd S D y (P V):H)‖^2≤_ at hsq
    rw [hCrop] at hsq
    have hb:‖∫ y,g y • (actualSpatialOdd S D y V:H)‖≤√K₀*‖(V:H)‖:=by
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
#print axioms XuGap.actualCenterBoostTimePoint_cont
#print axioms XuGap.actualCenterBoostTimePoint_bound
#print axioms XuGap.actualCenterBoostTimePoint_box
end XuGap
