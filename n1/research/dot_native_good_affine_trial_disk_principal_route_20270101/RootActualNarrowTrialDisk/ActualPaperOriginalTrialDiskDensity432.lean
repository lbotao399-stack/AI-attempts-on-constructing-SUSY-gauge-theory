import ActualPaperOriginalNarrowTrialDensityModulus432

/-! Literal original variable-stage disk: radius x/(1+log x)^30,
center c≥3x/4, actual radius at most three times r. For delayed
ell^30≥12, the same complex parameter has Re β≥x/2 and
|Im β/Re β|≤6/ell^30, and the actual complete marginal cardinal
then pays the narrow-strip modulus factor. -/
namespace Paper
noncomputable section

theorem actualPaperOriginalTrialDiskImagRatio432
    (β:ℂ)(x c ell:ℝ)(hx:0<x)(hell:0<ell)
    (hdel:12≤ell^30)(hc:3*x/4≤c)
    (hdisk:‖β-(c:ℂ)‖≤3*x/ell^30):
    0<β.re ∧ |β.im/β.re|≤6/ell^30:=by
  have hpow:0<ell^30:=pow_pos hell _
  have hd:3*x/ell^30≤x/4:=by
    apply (div_le_iff₀ hpow).2
    nlinarith [mul_le_mul_of_nonneg_left hdel hx.le]
  have hre:|β.re-c|≤3*x/ell^30:=by
    simpa using (Complex.abs_re_le_norm (β-(c:ℂ))).trans hdisk
  have him:|β.im|≤3*x/ell^30:=by
    simpa using (Complex.abs_im_le_norm (β-(c:ℂ))).trans hdisk
  have hr: x/2≤β.re:=by linarith [(abs_le.mp hre).1]
  have hr0:0<β.re:=by linarith
  refine ⟨hr0,?_⟩
  rw [abs_div,abs_of_pos hr0]
  apply (div_le_iff₀ hr0).2
  apply him.trans
  have hh:3*x/ell^30≤6/ell^30*β.re:=by
    have hmul:=mul_le_mul_of_nonneg_left hr (show 0≤6/ell^30 by positivity)
    calc
      _ = 6/ell^30*(x/2):=by ring
      _ ≤ _:=hmul
  exact hh

theorem actualPaperOriginalTrialDiskDensity432
    (β:ℂ)(x c ell C:ℝ)(I N:ℕ)(hx:0<x)(hell:0<ell)
    (hC:0≤C)(hdel:12≤ell^30)(hc:3*x/4≤c)
    (hdisk:‖β-(c:ℂ)‖≤3*x/ell^30)
    (hcard:(I:ℝ)≤C*ell^8*(N:ℝ)):
    (‖β‖/β.re)^((I:ℝ)/2)≤Real.exp (9*C*(N:ℝ)/ell^52):=by
  obtain ⟨hr,hs⟩:=actualPaperOriginalTrialDiskImagRatio432 β x c ell hx hell hdel hc hdisk
  have h:=actualPaperOriginalNarrowTrialDensityModulus432 β hr I N C 6 ell hC
    (by norm_num) hell hcard hs
  convert h using 1 <;> ring

end
end Paper
#print axioms Paper.actualPaperOriginalTrialDiskImagRatio432
#print axioms Paper.actualPaperOriginalTrialDiskDensity432
