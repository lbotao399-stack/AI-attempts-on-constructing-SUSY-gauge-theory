import XuGap.ActualPaddedWindowTimeZero
import XuGap.ActualLineConvolutionIntegralZero
import XuGap.ActualFrequencyRange
import XuGap.ActualPointWindowEq13
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap FourierTransform InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H)
omit [CompleteSpace H] in
theorem actualPaddedWindowSpatialShift (e:ℝ) (j k:ℕ) (D:H→L[ℂ]H) (x:Momentum) (t:ℝ) :
    actualWindowWave S e j (x+t • axis 0)*D*actualWindowWave S e k (-(x+t • axis 0)) =
      S.move (e⁻¹ • x)*(actualWindowWave S e j (t • axis 0)*D*
        actualWindowWave S e k ((-t) • axis 0))*S.move (e⁻¹ • (-x)) := by
  have h1:actualWindowWave S e j (x+t • axis 0)=
      S.move (e⁻¹ • x)*actualWindowWave S e j (t • axis 0):=by
    unfold actualWindowWave;rw [smul_add,S.move_add,mul_assoc]
  have h2:actualWindowWave S e k (-(x+t • axis 0))=
      actualWindowWave S e k ((-t) • axis 0)*S.move (e⁻¹ • (-x)):=by
    unfold actualWindowWave
    rw [show -(x+t • axis 0)=(-t) • axis 0+ -x by rw [neg_add,←neg_smul,add_comm],
      smul_add,S.move_add]
    rw [mul_assoc,(ActualUltraPreHilbert.actualWindow_move_commute (S:=S) e k (e⁻¹ • (-x))).eq,←mul_assoc]
  rw [h1,h2];noncomm_ring
theorem actualPaddedWindowFrequencyCutZero (n:ℕ) :
    ∃ J:ℕ,∀ j≥J+1,∀ e:ℝ,0<e→∀ (D:H→L[ℂ]H) (g:SpaceTest),
      g∈actualFrequencyRange n→
      (∫ x:Momentum,g x • (actualWindowWave S e j x*D*actualWindowWave S e 0 (-x)))=0:=by
  let b:=actualScalarProjectionBump actualTimeProjection n
  let hb:=actualScalarProjectionBump_smooth actualTimeProjection n
  let hc:=actualScalarProjectionBump_compact actualTimeProjection n
  let u:TimeTest:=(SchwartzMap.fourierTransformCLE ℂ).symm (compactTime hb hc)
  obtain ⟨R,hR⟩:=hc.isBounded.subset_closedBall (0:ℝ)
  obtain ⟨J,hJ⟩:=exists_nat_gt (2+2*Real.pi*max R 0)
  refine ⟨J,fun j hj e he D g hg=>?_⟩
  obtain ⟨f,hf⟩:=hg
  change actualFrequencyCut actualTimeProjection n f=g at hf
  have hu (x:ℝ) (hx:x∈Icc (j:ℝ) (j+2)) (y:ℝ) (hy:y∈Icc (0:ℝ) 2):
      timeFreq u (x-y)=0:=by
    rw [timeFreq_fourier]
    change (SchwartzMap.fourierTransformCLE ℂ) ((SchwartzMap.fourierTransformCLE ℂ).symm (compactTime hb hc))
      (-(x-y)/(2*Real.pi))=0
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change b (-(x-y)/(2*Real.pi))=0
    by_contra hz
    have h:=hR (subset_closure (show -(x-y)/(2*Real.pi)∈Function.support b from hz))
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at h
    have hj' : (J:ℝ)≤j:=by exact_mod_cast (show J≤j by omega)
    have hxy:0≤x-y:=by nlinarith [hx.1,hy.2,hJ,hj',Real.pi_pos,mul_nonneg (by positivity:0≤2*Real.pi) (le_max_right R 0)]
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hxy) (by positivity))] at h
    have hR':(x-y)≤2*Real.pi*R:=by
      have hh:(x-y)/(2*Real.pi)≤R:=by simpa only [neg_div,neg_neg] using h
      exact (div_le_iff₀ (by positivity)).mp hh |>.trans_eq (by ring)
    nlinarith [hx.1,hy.2,hJ,hj',mul_le_mul_of_nonneg_left (le_max_left R 0) (by positivity:0≤2*Real.pi)]
  let M(x:Momentum):H→L[ℂ]H:=actualWindowWave S e j x*D*actualWindowWave S e 0 (-x)
  have hM:Continuous M:=((actualWindowWave_cont S e he.le j).mul continuous_const).mul
    ((actualWindowWave_cont S e he.le 0).comp continuous_neg)
  have hB(x:Momentum):‖M x‖≤‖D‖:=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (actualWindowWave_contract S e 0 _)).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (actualWindowWave_contract S e j _))))
  have hz(x:Momentum):(∫ t:ℝ,u t • M (x+t • actualTimeAxis))=0:=by
    rw [actualTimeAxis_eq_axis]
    simp_rw [M,actualPaddedWindowSpatialShift]
    let N(t:ℝ):H→L[ℂ]H:=actualWindowWave S e j (t • axis 0)*D*actualWindowWave S e 0 ((-t) • axis 0)
    let L:=ContinuousLinearMap.mulLeftRight ℂ (H→L[ℂ]H) (S.move (e⁻¹ • x)) (S.move (e⁻¹ • (-x)))
    change (∫ t:ℝ,u t • L (N t))=0
    simp_rw [←map_smul]
    have hN (t:ℝ):N t=M (t • axis 0):=by simp [N,M,neg_smul]
    have hNc:Continuous N:=by
      rw [show N=fun t:ℝ=>M (t • axis 0) from funext hN]
      exact hM.comp (continuous_id.smul continuous_const)
    have hi:Integrable (fun t:ℝ=>u t • N t):=by
      apply (u.integrable.norm.mul_const ‖D‖).mono'
      · exact (u.continuous.smul hNc).aestronglyMeasurable
      · exact Eventually.of_forall fun t=>by
          refine (norm_smul (u t) (N t)).trans_le ?_
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          rw [hN]
          exact hB (t • axis 0)
    rw [L.integral_comp_comm hi,actualPaddedWindowTimeZero S e he j 0 D u (by simpa using hu),map_zero]
  rw [←hf]
  change (∫ x:Momentum, actualFrequencyMultiplier actualTimeProjection b hb hc f x • M x)=0
  rw [show actualTimeProjection=actualLineFrequency actualTimeAxis from rfl]
  simp_rw [actualFrequencyMultiplier_eq_lineConvolution]
  exact actualLineConvolution_integral_zero actualTimeAxis u f M hM (norm_nonneg _) hB hz
theorem actualFrequencyRange_of_compact_support (f:SpaceTest) (K:Set ℝ) (hK:IsCompact K)
    (hf:Function.support (𝓕 ⇑f)⊆actualTimeProjection ⁻¹' K):
    ∃ n:ℕ,f∈actualFrequencyRange n:=by
  obtain ⟨R,hR⟩:=hK.isBounded.subset_closedBall (0:ℝ)
  obtain ⟨n,hn⟩:=exists_nat_gt (max R 0)
  refine ⟨n,f,?_⟩
  change actualFrequencyCut actualTimeProjection n f=f
  apply (SchwartzMap.fourierTransformCLE ℂ).injective
  ext x
  rw [SchwartzMap.fourierTransformCLE_apply,SchwartzMap.fourierTransformCLE_apply]
  unfold actualFrequencyCut
  rw [actualFrequencyMultiplier_fourier]
  by_cases hfx:𝓕 ⇑f x=0
  · rw [hfx,zero_mul]
  · have hy:=hR (hf hfx)
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hy
    have hz:(((n:ℝ)+1)*(1+‖actualTimeProjection‖))⁻¹ • actualTimeProjection x∈
        Metric.closedBall (0:ℝ) (actualUnitBump : ContDiffBump (0:ℝ)).rIn:=by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
      change (((n:ℝ)+1)*(1+‖actualTimeProjection‖))⁻¹*|actualTimeProjection x|≤1
      rw [←div_eq_inv_mul,div_le_one (by positivity)]
      nlinarith [hy,hn,le_max_left R 0,mul_nonneg (show 0≤(n:ℝ)+1 by positivity) (norm_nonneg actualTimeProjection)]
    rw [actualScalarProjectionBump,actualUnitBump.one_of_mem_closedBall hz]
    simp
#print axioms XuGap.actualFrequencyRange_of_compact_support
#print axioms XuGap.actualPaddedWindowSpatialShift
#print axioms XuGap.actualPaddedWindowFrequencyCutZero
end XuGap
