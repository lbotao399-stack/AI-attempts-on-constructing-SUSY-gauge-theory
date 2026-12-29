import XuGap.OriginalMarkedRealLimit944
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Original finite marked witness pays margin before integrating the
same original repair tags. No pointwise convergence in the tags,
measurability of chosen witness frames, or tag independence needed. -/
noncomputable section
open Filter Topology MeasureTheory
namespace XuGap

theorem originalMarkedFiniteLower944 (A r a R x : ℝ) (q:ℂ)
    (ha:0≤a) (hR:0≤R) (hA:a≤A) (hr:R≤r)
    (hx:1/32≤x) (h:‖q-(r:ℂ)*(x:ℂ)‖≤r/64):
    a*R/64≤A*q.re:=by
  have hRe:=Complex.abs_re_le_norm (q-(r:ℂ)*(x:ℂ))
  rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hRe
  have hr0:=hR.trans hr
  have hxR: r*(1/32:ℝ)≤r*x:=mul_le_mul_of_nonneg_left hx hr0
  have hLow:r/64≤q.re:=by
    have hb:|q.re-r*x|≤r/64:=hRe.trans h
    linarith only [neg_le_of_abs_le hb,hxR]
  have hSmall:R/64≤r/64:=by linarith only [hr]
  have hc:0≤R/64:=by positivity
  have hq:=hc.trans (hSmall.trans hLow)
  calc
    a*R/64=a*(R/64):=by ring
    _≤A*q.re:=mul_le_mul hA (hSmall.trans hLow) hc (ha.trans hA)

variable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]

theorem originalMarkedTagLimitLower944 (f:ℕ→Ω→ℝ) (m b:ℝ)
    (hi:∀ j,Integrable (f j) μ)
    (hl:∀ j,∀ᵐ i ∂μ,m≤f j i)
    (lim:Tendsto (fun j=>∫ i,f j i ∂μ) atTop (𝓝 b)):
    m≤b:=by
  refine ge_of_tendsto lim (Eventually.of_forall fun j=>?_)
  have h:=integral_mono_ae (integrable_const m) (hi j) (hl j)
  simpa using h

#print axioms originalMarkedFiniteLower944
#print axioms originalMarkedTagLimitLower944
end XuGap
