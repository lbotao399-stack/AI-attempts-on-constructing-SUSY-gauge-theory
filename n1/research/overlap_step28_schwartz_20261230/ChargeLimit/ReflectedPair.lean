import ChargeLimit.Autocorrelation

/-! Reducing the two spatial integrations to the convolution
window. All integrals are absolutely convergent on the separated
slice, with an explicit compact support for Fubini. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R B C D J : ℝ}
variable {χ ζ : Profile} {j : Current} {H : ℝ → ℝ}
variable {a b c e Φ : ℝ} {P : ℝ → ℝ}
variable {φ ψ : Profile} {g₄ : Current}

def pair (φ : Profile) (j : Current) (t : ℝ) :=
  ∫ y, ∫ x, φ y * φ x * j t (y-x)

lemma pair_fubini (hc : Continuous φ) (hk : HasCompactSupport φ) (hj : Continuous (j t)) :
    Integrable (Function.uncurry (fun y z => φ y * φ (y-z) * j t z)) (volume.prod volume) := by
  have h : Continuous (Function.uncurry (fun y z => φ y * φ (y-z) * j t z)) := by
    simp only [Function.uncurry_def]
    exact ((hc.comp continuous_fst).mul (hc.comp (continuous_fst.sub continuous_snd))).mul
      (hj.comp continuous_snd)
  refine h.integrable_of_hasCompactSupport ?_
  have hi := (hk.isCompact.prod hk.isCompact).image
    (show Continuous (fun p : Space × Space => p.1-p.2) by fun_prop)
  refine HasCompactSupport.of_support_subset_isCompact (hk.isCompact.prod hi) ?_
  rintro ⟨y,z⟩ hy
  change φ y * φ (y-z) * j t z ≠ 0 at hy
  have h₁ : y ∈ tsupport φ := subset_tsupport φ (fun he => hy (by simp [he]))
  have h₂ : y-z ∈ tsupport φ := subset_tsupport φ (fun he => hy (by simp [he]))
  exact ⟨h₁,⟨(y,y-z),⟨h₁,h₂⟩,by simp⟩⟩

theorem pair_corr (hc : Continuous φ) (hk : HasCompactSupport φ) (hj : Continuous (j t)) :
    pair φ j t = read (corr φ) j t := by
  calc
    pair φ j t = ∫ y, ∫ z, φ y * φ (y-z) * j t z := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [← integral_sub_left_eq_self (fun x => φ y * φ x * j t (y-x)) volume y]
      simp
    _ = ∫ z, ∫ y, φ y * φ (y-z) * j t z := integral_integral_swap (pair_fubini hc hk hj)
    _ = read (corr φ) j t := by simp only [read,corr,integral_mul_const]

theorem pair_panel (p : Shape φ) (hR : 0 < R) (hj : Continuous (j t)) :
    pair (scale φ R) j t = R^3 * panel (corr φ) j R t := by
  have hc : Continuous (scale φ R) :=
    p.smooth.continuous.comp (show Continuous (fun z : Space => R⁻¹ • z) by fun_prop)
  have hk : HasCompactSupport (scale φ R) := p.compact.comp_smul (inv_ne_zero hR.ne')
  rw [pair_corr hc hk hj,panel,read,read,← integral_const_mul]
  simp only [corr_scale φ hR,mul_assoc]

end ChargeLimit.VacuumSign
