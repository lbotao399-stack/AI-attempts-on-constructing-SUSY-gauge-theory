import SelectedSector.MassShell

/-! Integrate a pointwise inequality affine in the physical generator
and the null translation. This avoids division by the energy on
the vacuum atom. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1700000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {d e : ℝ}

theorem positive_symbol {B : H →L[ℂ] H} {f : FourMomentum → ℂ} (h : ReadsSymbol S B f)
    (hp : ∀ p ∈ jointSupport S.μ, 0 ≤ (f p).re) (x : H) :
    0 ≤ (⟪x,B x⟫_ℂ).re := by
  rw [←h.2,S.measure h.1]
  by_cases hi : Integrable f (S.μ x)
  · exact le_trans (integral_nonneg_of_ae ((support_ae S x).mono hp) :
        0 ≤ ∫ p, (f p).re ∂S.μ x) (integral_re hi).le
  rw [integral_undef hi]
  exact le_rfl

theorem band_floor (hm : ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2)
    (he : 0 ≤ e) (u : WeylPair) (t : ℝ) (p : FourMomentum) (hp : p ∈ jointSupport S.μ) :
    0 ≤ ((2:ℂ) * raySymbol e u p +
      (↑(spinRay u 0 * t^2) : ℂ) * (firstMoment e p : ℂ) -
      (↑(spinRay u 0 * (2*t*d)) : ℂ) * (energySymbol e p - energySymbol 0 p)).re := by
  have hf := S.support_future p hp
  rw [(S.ray_direction e u).2 p hf]
  by_cases h : p.1 ≤ e
  · rcases hm p hp with h₀|h₁
    · subst p
      simp [energySymbol,firstMoment,he]
    by_cases h₂ : p = 0
    · subst p
      simp [energySymbol,firstMoment,he]
    have he₁ : 0 < p.1 := by
      by_contra! hh
      exact h₂ (Prod.ext (le_antisymm hh ((norm_nonneg _).trans hf))
        (norm_eq_zero.mp (le_antisymm (hf.trans hh) (norm_nonneg _))))
    simp only [energySymbol,if_pos h,if_neg (not_le.mpr he₁),firstMoment,
      max_eq_left he₁.le,mul_one,sub_zero,Complex.sub_re,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero]
    have hu : 0 ≤ spinRay u 0 := by
      rw [spinRay_time]
      exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have k := mul_le_mul_of_nonneg_left (mass_quadratic hf (norm_nonneg _) h₁ t) hu
    linarith only [k,spin_lower p u]
  · have h0 : ¬ p.1 ≤ 0 := fun h₀ => h (h₀.trans he)
    simp [energySymbol,firstMoment,h,h0]

theorem ray_floor (hm : ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2)
    (he : 0 ≤ e) (u : WeylPair) (t : ℝ) (x : H) :
    spinRay u 0 * (2*t*d) * (⟪x,S.cut e x - S.cut 0 x⟫_ℂ).re ≤
      2 * (⟪x,S.rayMoment e u x⟫_ℂ).re +
      spinRay u 0 * t^2 * (⟪x,S.HP e x⟫_ℂ).re := by
  have hb : ReadsSymbol S (S.HP e) (fun p => (firstMoment e p:ℂ)) :=
    ⟨firstMoment_bounded _,rfl⟩
  have hc (y) : ReadsSymbol S (S.cut y) (energySymbol y) := ⟨energySymbol_bounded _,rfl⟩
  have h := positive_symbol ((((S.read_ray e u).smul 2).add
    (hb.smul (spinRay u 0 * t^2:ℝ))).sub (((hc e).sub (hc 0)).smul (spinRay u 0 * (2*t*d):ℝ)))
    (band_floor hm he u t) x
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,inner_sub_right,inner_add_right,inner_smul_right,
    inner_smul_right,inner_smul_right,Complex.sub_re,Complex.add_re] at h
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,
    Complex.im_ofNat,zero_mul,sub_zero,sub_nonneg] using h

#print axioms XuGap.SelectedSector.positive_symbol
#print axioms XuGap.SelectedSector.band_floor
#print axioms XuGap.SelectedSector.ray_floor
end XuGap.SelectedSector
