import XuGap.ActualFourierInverseProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Data.Real.Pi.Bounds
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap FourierTransform ComplexConjugate InnerProductSpace
namespace XuGap

theorem actualSchwartz_temperate (f : 𝓢(Momentum,ℂ)) :
    Function.HasTemperateGrowth (⇑f) := by
  refine ⟨f.smooth',fun n=>?_⟩
  obtain ⟨C,hC⟩ := f.decay' 0 n
  exact ⟨0,C,fun x=>by simpa only [pow_zero,one_mul,mul_one] using hC x⟩

theorem actualTransferProfile_real (x : Momentum) : conj (transferProfile x)=transferProfile x := by
  change conj (frequencyCut x:ℂ)=(frequencyCut x:ℂ)
  simp

theorem actualTransferProfile_even (x : Momentum) : transferProfile (-x)=transferProfile x := by
  change (frequencyCut (-x):ℂ)=(frequencyCut x:ℂ)
  rw [frequencyCut.neg]

theorem actualTransferProfile_support (k : Momentum) (h : transferProfile k≠0) : ‖k‖≤1 := by
  by_contra! h'
  have hp : frequencyCut.rOut ≤ ‖k‖ := by
    change 2/(2*π)≤‖k‖
    have := Real.pi_gt_three
    apply le_trans _ h'.le
    exact (div_le_iff₀ (by positivity : 0<2*π)).2 (by linarith)
  apply h
  change (frequencyCut k:ℂ)=0
  rw [frequencyCut.zero_of_le_dist (by rw [dist_zero_right];exact hp),Complex.ofReal_zero]

theorem actualTransferKernel_real (x : Momentum) :
    conj (inverseKernel transferProfile x)=inverseKernel transferProfile x := by
  simp_rw [actualInverseKernel_inverse,Real.fourierIntegralInv_eq',smul_eq_mul]
  rw [← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with k
  rw [map_mul,actualTransferProfile_real,actualTransferProfile_even,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,inner_neg_left]
  congr 1
  push_cast
  ring_nf

theorem actualTransferKernel_zero : 0<(inverseKernel transferProfile 0).re := by
  rw [actualInverseKernel_inverse,Real.fourierIntegralInv_eq']
  simp only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul]
  rw [show (∫ x, transferProfile x)=(↑(∫ x,frequencyCut x):ℂ) from integral_complex_ofReal]
  rw [Complex.ofReal_re]
  exact frequencyCut.integral_pos

def actualPositiveRaw : 𝓢(Momentum,ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
    (actualSchwartz_temperate (inverseKernel transferProfile)) (inverseKernel transferProfile)

theorem actualPositiveRaw_apply (x : Momentum) : actualPositiveRaw x = (‖inverseKernel transferProfile x‖^2:ℝ) := by
  change (inverseKernel transferProfile x)*(inverseKernel transferProfile x)=_
  nth_rw 2 [← actualTransferKernel_real x]
  rw [Complex.mul_conj,Complex.sq_norm]

theorem actualPositiveRaw_nonneg (x : Momentum) : 0≤(actualPositiveRaw x).re := by
  rw [actualPositiveRaw_apply,Complex.ofReal_re]
  positivity

theorem actualPositiveRaw_zero : 0<(actualPositiveRaw 0).re := by
  have hp := actualTransferKernel_zero
  have hn : inverseKernel transferProfile 0≠0 := by
    intro he
    rw [he,Complex.zero_re] at hp
    exact (lt_irrefl _ hp)
  rw [actualPositiveRaw_apply,Complex.ofReal_re]
  exact sq_pos_of_pos (norm_pos_iff.mpr hn)

def actualPositiveMass : ℝ := ∫ x, (actualPositiveRaw x).re
theorem actualPositiveMass_pos : 0<actualPositiveMass := by
  unfold actualPositiveMass
  have hi : Integrable (fun x=>(actualPositiveRaw x).re) := Complex.reCLM.integrable_comp actualPositiveRaw.integrable
  exact (integral_pos_iff_support_of_nonneg actualPositiveRaw_nonneg hi).mpr
    ((Complex.continuous_re.comp actualPositiveRaw.continuous).isOpen_support.measure_pos volume
      ⟨0,ne_of_gt actualPositiveRaw_zero⟩)

def actualPositiveWeight : 𝓢(Momentum,ℂ) := (↑actualPositiveMass⁻¹:ℂ) • actualPositiveRaw
def actualPositiveFreq : 𝓢(Momentum,ℂ) := SchwartzMap.fourierTransformCLE ℂ actualPositiveWeight

theorem actualPositiveFreq_inverse : inverseKernel actualPositiveFreq=actualPositiveWeight := by
  rw [inverseKernel,actualPositiveFreq,ContinuousLinearEquiv.symm_apply_apply]

theorem actualPositiveWeight_real (x : Momentum) :
    actualPositiveWeight x=(↑((actualPositiveWeight x).re):ℂ) := by
  rw [actualPositiveWeight,SchwartzMap.smul_apply,actualPositiveRaw_apply,smul_eq_mul,← Complex.ofReal_mul,Complex.ofReal_re]

theorem actualPositiveWeight_nonneg (x : Momentum) : 0≤(actualPositiveWeight x).re := by
  rw [actualPositiveWeight,SchwartzMap.smul_apply,actualPositiveRaw_apply,smul_eq_mul,← Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_nonneg (inv_nonneg.mpr actualPositiveMass_pos.le) (sq_nonneg _)

theorem actualPositiveWeight_zero : 0<(actualPositiveWeight 0).re := by
  have h := actualPositiveRaw_zero
  rw [actualPositiveRaw_apply,Complex.ofReal_re] at h
  rw [actualPositiveWeight,SchwartzMap.smul_apply,actualPositiveRaw_apply,smul_eq_mul,← Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_pos (inv_pos.mpr actualPositiveMass_pos) h

theorem actualPositiveWeight_mass : (∫ x,actualPositiveWeight x)=(1:ℂ) := by
  unfold actualPositiveWeight
  simp only [SchwartzMap.smul_apply]
  rw [integral_smul,smul_eq_mul]
  have he : (∫ x,actualPositiveRaw x)=(↑actualPositiveMass:ℂ) := by
    unfold actualPositiveMass
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with x
    rw [actualPositiveRaw_apply,Complex.ofReal_re]
  rw [he,← Complex.ofReal_mul,inv_mul_cancel₀ actualPositiveMass_pos.ne',Complex.ofReal_one]

theorem actualPositiveWeight_L1 : (∫ x,‖actualPositiveWeight x‖)=1 := by
  have h : (∫ x,(actualPositiveWeight x).re)=1 := by
    calc
      _ = (∫ x,actualPositiveWeight x).re := by
        simpa only [RCLike.re_eq_complex_re] using (integral_re (μ:=volume) (actualPositiveWeight.integrable (μ:=volume)))
      _ = 1 := by rw [actualPositiveWeight_mass,Complex.one_re]
  have he (x:Momentum) : ‖actualPositiveWeight x‖=(actualPositiveWeight x).re := by
    nth_rw 1 [actualPositiveWeight_real]
    rw [Complex.norm_real,Real.norm_of_nonneg (actualPositiveWeight_nonneg x)]
  simp_rw [he]
  exact h

theorem actualPositiveFreq_support (k : Momentum) (h : actualPositiveFreq k≠0) : ‖k‖≤2 := by
  by_contra! hk
  apply h
  rw [actualPositiveFreq,actualPositiveWeight,map_smul,SchwartzMap.smul_apply,
    SchwartzMap.fourierTransformCLE_apply]
  change (↑actualPositiveMass⁻¹:ℂ) • 𝓕 (fun x=>inverseKernel transferProfile x*inverseKernel transferProfile x) k=0
  rw [actualFourier_inverse_product_support _ _ actualTransferProfile_support actualTransferProfile_support _ hk,smul_zero]

#print axioms XuGap.actualSchwartz_temperate
#print axioms XuGap.actualTransferProfile_real
#print axioms XuGap.actualTransferProfile_even
#print axioms XuGap.actualTransferProfile_support
#print axioms XuGap.actualTransferKernel_real
#print axioms XuGap.actualTransferKernel_zero
#print axioms XuGap.actualPositiveRaw_apply
#print axioms XuGap.actualPositiveRaw_nonneg
#print axioms XuGap.actualPositiveRaw_zero
#print axioms XuGap.actualPositiveMass_pos
#print axioms XuGap.actualPositiveFreq_inverse
#print axioms XuGap.actualPositiveWeight_real
#print axioms XuGap.actualPositiveWeight_nonneg
#print axioms XuGap.actualPositiveWeight_zero
#print axioms XuGap.actualPositiveWeight_mass
#print axioms XuGap.actualPositiveWeight_L1
#print axioms XuGap.actualPositiveFreq_support
end XuGap