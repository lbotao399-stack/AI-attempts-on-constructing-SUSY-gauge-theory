import HaarPatch

/-! Original magnetic Held lower uses only the a.e. lower bound on
its exact native patch; no global continuous choice of reading
frame required. Same physical Haar and compensated integrals. -/
namespace XuGap.MagneticGrid
noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
set_option maxHeartbeats 1200000
variable {n:ℕ}

theorem originalNativePatchIntegralAE944 (V:Config n) (r b:ℝ) (f:Config n→ℝ)
    (hi:Integrable f (linkMeasure n))
    (hpos:∀ᵐ U ∂linkMeasure n,0≤f U)
    (hm:∀ᵐ U ∂((linkMeasure n).restrict (patch V r)),b≤f U):
    (linkMeasure n).real (patch V r)*b≤∫ U,f U ∂linkMeasure n:=by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have h:=setIntegral_mono_ae_restrict (μ:=linkMeasure n) (f:=fun _=>b)
    (integrable_const b).integrableOn hi.integrableOn hm
  rw [setIntegral_const,smul_eq_mul] at h
  exact h.trans (setIntegral_le_integral hi hpos)

theorem originalNativePatchQuotientAE944 (V:Config n) {r b D Z:ℝ}
    (hr:0<r) (hb:0<b) (hz:0<Z) (hupper:Z≤D)
    (f:Config n→ℝ) (hi:Integrable f (linkMeasure n))
    (hpos:∀ᵐ U ∂linkMeasure n,0≤f U)
    (hm:∀ᵐ U ∂((linkMeasure n).restrict (patch V r)),b≤f U):
    0<(linkMeasure n).real (patch V r)*b/D ∧
      (linkMeasure n).real (patch V r)*b/D≤(∫ U,f U ∂linkMeasure n)/Z:=by
  have p:=mul_pos (patch_positive V hr) hb
  exact ⟨div_pos p (hz.trans_le hupper),(div_le_div_of_nonneg_left p.le hz hupper).trans
    (div_le_div_of_nonneg_right (originalNativePatchIntegralAE944 V r b f hi hpos hm) hz.le)⟩

/-- The same compensated physical marked/vacuum densities may have
independently chosen a.e. field frame on their own distinct patches.
The ratio uses their ORIGINAL full integrals, not a patch normalized
law. -/
theorem originalNativeTwoPatchRatioAE944 (P V:Config n) {rp rv bp bv C:ℝ}
    (hP:0<rp) (hV:0<rv) (hbP:0<bp) (hbV:0<bv)
    (f g:Config n→ℝ) (hf:Integrable f (linkMeasure n)) (hg:Integrable g (linkMeasure n))
    (hfpos:∀ᵐ U ∂linkMeasure n,0≤f U) (hgpos:∀ᵐ U ∂linkMeasure n,0≤g U)
    (hpm:∀ᵐ U ∂((linkMeasure n).restrict (patch P rp)),bp≤f U)
    (hvm:∀ᵐ U ∂((linkMeasure n).restrict (patch V rv)),bv≤g U)
    (hupper:(∫ U,g U ∂linkMeasure n)≤C):
    0<(∫ U,g U ∂linkMeasure n) ∧ 0<(∫ U,f U ∂linkMeasure n) ∧
      (linkMeasure n).real (patch P rp)*bp/C≤
        (∫ U,f U ∂linkMeasure n)/(∫ U,g U ∂linkMeasure n):=by
  have h1:0<∫ U,g U ∂linkMeasure n:=
    (mul_pos (patch_positive V hV) hbV).trans_le
      (originalNativePatchIntegralAE944 V rv bv g hg hgpos hvm)
  have h2:0<∫ U,f U ∂linkMeasure n:=
    (mul_pos (patch_positive P hP) hbP).trans_le
      (originalNativePatchIntegralAE944 P rp bp f hf hfpos hpm)
  exact ⟨h1,h2,(originalNativePatchQuotientAE944 P hP hbP h1 hupper f hf hfpos hpm).2⟩

#print axioms originalNativePatchIntegralAE944
#print axioms originalNativePatchQuotientAE944
#print axioms originalNativeTwoPatchRatioAE944
end
end XuGap.MagneticGrid
