import ChargeLimit.FourierScale

/-! Translates and positive dilates of one Schwartz function with
nonzero integral are total. Integrate the vanishing translated
functionals against Fourier tests. In frequency space the resulting
multipliers converge strongly to a nonzero constant. -/
noncomputable section
open Paper Filter MeasureTheory FourierTransform
open scoped Topology FourierTransform
namespace ChargeLimit.Physical
open Tubes

variable {f : Test} (L : Test →L[ℂ] ℂ)

theorem total_dilates (hu : (∫ a, f a) ≠ 0)
    (h : ∀ s : ℝ, 0 < s → ∀ a, L (shiftBy a (dilate s f)) = 0) (v : Test) :
    L v = 0 := by
  let G := L.comp (fourierCLM ℂ Test)
  let J := ContinuousLinearMap.id ℝ X
  let p := 𝓕⁻ v
  have hz (s : ℝ) (hs : 0 < s) : G (radial (𝓕⁻ f) p s) = 0 := by
    have he := (integrate_waves G (𝓕⁻ (dilate s f)) (𝓕 p) J J
      (fun a b => real_inner_comm _ _)).2
    have hm (a : X) : G (modulate (𝓕⁻ (dilate s f)) (J a)) = 0 := by
      refine Eq.trans ?_ (h s hs a)
      apply congrArg L
      ext x
      change 𝓕 (modulate (𝓕⁻ (dilate s f)) a) x = _
      rw [transform_modulate,fourier_fourierInv_eq,shiftBy_apply]
    have hc : multiplier J p (𝓕⁻ (dilate s f)) = (s:ℂ)^4 • radial (𝓕⁻ f) p s := by
      ext x
      rw [mult_apply,inv_dilate hs,smul_apply,radial_apply,smul_eq_mul]
      change p x * _ = _
      ring
    simp only [hm,mul_zero,integral_zero,fourierInv_fourier_eq,hc,map_smul,smul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))
  have ht := (G.continuous.comp (continuous_radial (𝓕⁻ f) p)).continuousWithinAt
    (x:=0) (s:=Set.Ioi 0)
  have hzero := tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (eventually_mem_nhdsWithin.mono fun s hs => (hz s hs).symm))
  have hc : radial (𝓕⁻ f) p 0 = (∫ a, f a) • p := by
    ext x
    rw [radial_apply,zero_smul,inv_at_zero,smul_apply,smul_eq_mul]
  rw [Function.comp_apply,hc,map_smul,smul_eq_mul] at hzero
  have hl : L (𝓕 (𝓕⁻ v)) = 0 := (mul_eq_zero.mp hzero).resolve_left hu
  rwa [fourier_fourierInv_eq] at hl

end ChargeLimit.Physical
