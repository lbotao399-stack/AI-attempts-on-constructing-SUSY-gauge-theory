import OriginalActualPredictorTrueMean851

/-! Quantitative quadratic normalization strike of the actual
original quaternion mean. Same true nonnegative normalized
frame/connector weights, no independent fit. Source-only. -/
namespace XuGap.ActualPredictorTrueMean851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851 ActualRepairPathCompatibility851
open scoped BigOperators InnerProductSpace
noncomputable section
variable {I:Type}[Fintype I]

theorem actualOldMeanNormUpper432(X:I→SU2) (w:I→ℝ)
    (hw:∀i,0≤w i) (hs:∑i,w i=1):‖actualAvg X w‖≤1:=by
  unfold actualAvg
  refine (norm_sum_le _ _).trans_eq ?_
  simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw _),qvecNorm,mul_one]
  exact hs

theorem actualOldNormalizedMeanQuadratic432(X:I→SU2) (w:I→ℝ)
    (hw:∀i,0≤w i) (hs:∑i,w i=1) (hn:actualAvg X w≠0):
    ‖qvec (normalizedGroup (actualAvg X w) hn)-actualAvg X w‖≤
      (∑i,w i*chord (X i)^2)/2:=by
  let A:=actualAvg X w
  have hpos:0<‖A‖:=norm_pos_iff.mpr hn
  have hupper:‖A‖≤1:=actualOldMeanNormUpper432 X w hw hs
  have hv:1≤‖A‖⁻¹:=by
    rw [←one_div]
    apply (le_div_iff₀ hpos).2
    simpa using hupper
  have hdist:‖qvec (normalizedGroup A hn)-A‖=1-‖A‖:=by
    rw [normalizedGroupRead,normalizedVector,
      show ‖A‖⁻¹ • A-A=(‖A‖⁻¹-1) • A by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hv),
      sub_mul,inv_mul_cancel₀ hpos.ne',one_mul]
  have h:=actualObjectiveRead X w hs 1
  have hinner:=real_inner_le_norm (qvec (1:SU2)) A
  rw [qvecNorm,one_mul] at hinner
  have hobj:actualObjective X w 1=∑i,w i*chord (X i)^2:=by
    simp [actualObjective,chordInv]
  rw [hobj] at h
  change ‖qvec (normalizedGroup A hn)-A‖≤_
  rw [hdist]
  linarith

theorem actualOldNormalizedMeanSupQuadratic432(X:I→SU2) (w:I→ℝ)
    (hw:∀i,0≤w i) (hs:∑i,w i=1) (hn:actualAvg X w≠0)
    (ε:ℝ) (hε:0≤ε) (hX:∀i,chord (X i)≤ε):
    ‖qvec (normalizedGroup (actualAvg X w) hn)-actualAvg X w‖≤ε^2/2:=by
  refine (actualOldNormalizedMeanQuadratic432 X w hw hs hn).trans ?_
  apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).2
  calc
    _≤∑i,w i*ε^2:=Finset.sum_le_sum (fun i _=>
      mul_le_mul_of_nonneg_left (by nlinarith [show 0≤chord (X i) by unfold chord; positivity,hX i]) (hw i))
    _=ε^2:=by rw [←Finset.sum_mul,hs,one_mul]
end
end XuGap.ActualPredictorTrueMean851

