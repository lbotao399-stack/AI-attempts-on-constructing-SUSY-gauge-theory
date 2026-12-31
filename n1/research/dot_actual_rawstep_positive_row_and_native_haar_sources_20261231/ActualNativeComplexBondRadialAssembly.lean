import ActualNativeHaarRadialMomentEquality
import XuGap.OriginalNativeComplexRosterAbs944
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Populate the two EXACT radial partition equalities of the
actual original extracted bond Haar roster, after the physical
Haar scalar moment proof. Source-only, not replayed. -/
noncomputable section
namespace XuGap.ActualNativeComplexBondRadialAssembly
open MeasureTheory Complex
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeSU2HaarRotorCoordinates
open XuGap.ActualNativeHaarRadialMomentEquality

def traceSeriesCoeff (s:ℂ)(k:ℕ):ℂ:=s^k/(k! :ℂ)

private theorem traceSeriesCoeff_norm_summable (s:ℂ):
    Summable (fun k=>‖traceSeriesCoeff s k‖):=by
  exact NormedSpace.norm_expSeries_div_summable s

private theorem traceSeries_pointwise (s:ℂ)(x:ℝ):
    (∑'k:ℕ,traceSeriesCoeff s k*(x:ℂ)^k)=Complex.exp (s*(x:ℂ)):=by
  rw [Complex.exp_eq_exp_ℂ,←(NormedSpace.expSeries_div_hasSum_exp (s*(x:ℂ))).tsum_eq]
  apply tsum_congr
  intro k
  unfold traceSeriesCoeff
  rw [mul_pow]
  ring

/-- The same absolute exponential series estimate used twice
below, on the actual compact Haar probability and the actual
finite radial interval respectively. The weight is the actual
sin² or the literal one. -/
private theorem traceSeries_integral {S:Type*}[MeasurableSpace S]
    (μ:Measure S)[IsFiniteMeasure μ](q w:S→ℝ)
    (hq:Measurable q)(hw:Measurable w)
    (hqb:∀x,|q x|≤1)(hwb:∀x,|w x|≤1)(s:ℂ):
    (∫x,Complex.exp (s*(q x:ℂ))*(w x:ℂ) ∂μ)=
      ∑'k:ℕ,traceSeriesCoeff s k*
        (∫x,((q x:ℂ)^k)*(w x:ℂ) ∂μ):=by
  let F:=fun (k:ℕ)(x:S)=>traceSeriesCoeff s k*((q x:ℂ)^k)*(w x:ℂ)
  have hb (k:ℕ)(x:S):‖F k x‖≤‖traceSeriesCoeff s k‖:=by
    have hq':‖(q x:ℂ)^k‖≤1:=by
      rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hqb x)
    have hw':‖(w x:ℂ)‖≤1:=by simpa using hwb x
    rw [show ‖F k x‖=‖traceSeriesCoeff s k‖*‖(q x:ℂ)^k‖*‖(w x:ℂ)‖ by
      simp [F,norm_mul]]
    calc
      _≤‖traceSeriesCoeff s k‖*1*1:=
        mul_le_mul (mul_le_mul_of_nonneg_left hq' (norm_nonneg _)) hw'
          (norm_nonneg _) (by positivity)
      _= _:=by ring
  have hi(k:ℕ):Integrable (F k) μ:=
    Integrable.of_bound
      ((measurable_const.mul ((Complex.continuous_ofReal.measurable.comp hq).pow_const k)).mul
        (Complex.continuous_ofReal.measurable.comp hw)).aestronglyMeasurable
      _ (Eventually.of_forall (hb k))
  have hsum:Summable (fun k=>∫x,‖F k x‖ ∂μ):=by
    apply Summable.of_nonneg_of_le (fun _=>integral_nonneg fun _=>norm_nonneg _)
      (g:=fun k=>‖traceSeriesCoeff s k‖*μ.real Set.univ)
    · intro k
      have h:=integral_mono_of_nonneg
        (Eventually.of_forall fun x=>norm_nonneg (F k x))
        (integrable_const (‖traceSeriesCoeff s k‖:ℝ))
        (Eventually.of_forall (hb k))
      simpa [integral_const,Measure.real] using h
    · exact (traceSeriesCoeff_norm_summable s).mul_right _
  have he:=integral_tsum_of_summable_integral_norm hi hsum
  have hp:(fun x=>∑'k,F k x)=(fun x=>Complex.exp (s*(q x:ℂ))*(w x:ℂ)):=by
    funext x
    unfold F
    rw [tsum_mul_right,traceSeries_pointwise]
  rw [hp] at he
  rw [←he]
  apply tsum_congr
  intro k
  unfold F
  simp_rw [mul_assoc]
  exact integral_const_mul _ _

theorem actual_native_haar_trace_exp (s:ℂ):
    (∫u:SU2,Complex.exp (s*(q0 u:ℂ)) ∂gaugeHaar)=
      ∑'k:ℕ,traceSeriesCoeff s k*(haarMoment k:ℂ):=by
  have h:=traceSeries_integral gaugeHaar q0 (fun _=>1) q0_continuous.measurable
    measurable_const actual_q0_bound (fun _=>by norm_num) s
  simp only [Complex.ofReal_one,mul_one] at h
  rw [h]
  apply tsum_congr
  intro k
  congr 1
  simp_rw [←Complex.ofReal_pow,integral_complex_ofReal]
  rfl

private def radialMeasure:Measure ℝ:=volume.restrict (Set.Ioc 0 Real.pi)

private instance : IsFiniteMeasure radialMeasure:=by
  unfold radialMeasure
  infer_instance

theorem actual_radial_trace_exp (s:ℂ):
    (2/Real.pi:ℝ) • (∫x in (0:ℝ)..Real.pi,
      Complex.exp (s*(Real.cos x:ℂ))*((Real.sin x)^2:ℝ))=
      ∑'k:ℕ,traceSeriesCoeff s k*(radialMoment k:ℂ):=by
  have h:=traceSeries_integral radialMeasure Real.cos
    (fun x=>(Real.sin x)^2) Real.continuous_cos.measurable
    (Real.continuous_sin.pow 2).measurable
    (fun x=>abs_le.mpr ⟨Real.neg_one_le_cos x,Real.cos_le_one x⟩)
    (fun x=>by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [Real.sin_sq_add_cos_sq x]) s
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  change (2/Real.pi:ℝ) • (∫x,Complex.exp (s*(Real.cos x:ℂ))*
    ((Real.sin x)^2:ℝ) ∂radialMeasure)=_
  rw [h,Complex.real_smul,←tsum_mul_left]
  apply tsum_congr
  intro k
  rw [mul_left_comm]
  congr 1
  unfold radialMoment
  rw [Complex.ofReal_mul,intervalIntegral.integral_of_le Real.pi_pos.le]
  push_cast
  simp_rw [←Complex.ofReal_pow,←Complex.ofReal_mul,integral_complex_ofReal]
  rfl

/-- EXACT identity on literal native original SU2, no radial
matching premise left in this source contract. -/
theorem actual_native_haar_radial_trace_exp (s:ℂ):
    (∫u:SU2,Complex.exp (s*(q0 u:ℂ)) ∂gaugeHaar)=
      (2/Real.pi:ℝ) • (∫x in (0:ℝ)..Real.pi,
        Complex.exp (s*(Real.cos x:ℂ))*((Real.sin x)^2:ℝ)):=by
  rw [actual_native_haar_trace_exp,actual_radial_trace_exp]
  simp_rw [actual_all_radial_moment]

theorem actual_native_complex_radial (β:ℂ)(κ:ℝ):
    originalNativeComplexZ944 β κ=
      (2/Real.pi:ℝ) • originalNoiseBetaPartition944 β κ:=by
  unfold originalNativeComplexZ944 originalNativeComplexRaw944 originalNoiseBetaPartition944
  simp_rw [actual_price_q0,originalCompactNoisePrice944,Complex.ofReal_sub,Complex.ofReal_one,
    show ∀x:ℂ,-(κ:ℂ)*β*(1-x)=-(κ:ℂ)*β+((κ:ℂ)*β)*x from fun x=>by ring,
    Complex.exp_add,mul_assoc]
  rw [integral_const_mul,intervalIntegral.integral_const_mul,
    actual_native_haar_radial_trace_exp]
  simp [Complex.real_smul,mul_assoc,mul_left_comm]

/-- Real radial normalization is the real case of the very
same native complex identity, not a new Haar rule. -/
theorem actual_native_real_radial (y:ℝ):
    originalNativeBondZ944 y=(2/Real.pi)*originalCompactNoiseZ944 y:=by
  have h:=congrArg Complex.re (actual_native_complex_radial (y:ℂ) 1)
  have hC:originalNativeComplexZ944 (y:ℂ) 1=(originalNativeBondZ944 y:ℂ):=by
    unfold originalNativeComplexZ944 originalNativeComplexRaw944 originalNativeBondZ944
      originalNativeBondRaw944
    simp only [Complex.ofReal_one,neg_one_mul,←Complex.ofReal_neg,
      ←Complex.ofReal_mul,←Complex.ofReal_exp,integral_complex_ofReal]
  have hR:originalNoiseBetaPartition944 (y:ℂ) 1=(originalCompactNoiseZ944 y:ℂ):=by
    unfold originalNoiseBetaPartition944 originalCompactNoiseZ944 originalCompactNoiseRadial944
    simp only [Complex.ofReal_one,neg_one_mul,←Complex.ofReal_neg,
      ←Complex.ofReal_mul,←Complex.ofReal_exp,intervalIntegral.integral_ofReal]
  rw [hC,hR] at h
  simpa [Complex.real_smul,Complex.mul_re] using h

theorem actual_complex_roster_strip_radial_paid {K:Type*}[Fintype K]
    (β:ℂ)(κ:ℝ)(hκ:0<κ)(hY:1≤κ*β.re)
    (hsmall:((-κ*β.im)^2/2)*(originalNoiseMomentConstant944 2/(κ*β.re)^2)≤1/2)
    (Q:K→SU2):
    (∫V:K→SU2,‖originalComplexRosterDensity944 β κ Q V‖
      ∂(Measure.pi fun _ :K=>gaugeHaar))≤
      Real.exp ((Fintype.card K:ℝ)*((β.im/β.re)^2*originalNoiseMomentConstant944 2)):=by
  exact originalComplexRosterStrip944 β κ hκ hY hsmall
    (actual_native_complex_radial β κ) (actual_native_real_radial (κ*β.re)) Q

end XuGap.ActualNativeComplexBondRadialAssembly
#print axioms XuGap.ActualNativeComplexBondRadialAssembly.actual_complex_roster_strip_radial_paid
