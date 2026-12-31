import ChargeLimit.Translations

/-! A character is nonnegative on operators with nonnegative real
quadratic form, in the sense of real parts. This direct estimate
also works without choosing an order on complex numbers. -/
noncomputable section
open Filter MeasureTheory WeakDual
open scoped Topology InnerProductSpace
namespace ChargeLimit.Spectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma bound (b : H →L[ℂ] H) (h : ∀ v, 0 ≤ (⟪v,b v⟫_ℂ).re)
    {c : ℝ} (hc : 0 ≤ c) :
    ‖(c:ℂ) • (1 : H →L[ℂ] H) - b‖ ≤ Real.sqrt (c^2 + ‖b‖^2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖(c:ℂ) • v - b v‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq (𝕜:=ℂ),inner_smul_left,Complex.conj_ofReal,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,mul_pow,mul_pow,
    Real.sq_sqrt (by positivity),add_mul]
  have hm := pow_le_pow_left₀ (norm_nonneg _) (b.le_opNorm v) 2
  rw [mul_pow] at hm
  simp only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith [mul_nonneg hc (h v)]

namespace Rep
variable (R : Rep H)

abbrev Character := characterSpace ℂ R.algebra

lemma characters_separate {b : R.algebra} (h : ∀ φ : R.Character, φ b = 0) : b = 0 := by
  apply (gelfandTransform_isometry R.algebra).injective
  rw [map_zero]
  exact ContinuousMap.ext h

lemma contractive (φ : R.Character) (b : R.algebra) : ‖φ b‖ ≤ ‖b‖ :=
  NonUnitalStarAlgHom.norm_apply_le φ b

lemma accretive (φ : R.Character) (b : R.algebra) (h : ∀ v, 0 ≤ (⟪v,b.val v⟫_ℂ).re) :
    0 ≤ (φ b).re := by
  by_contra! hn
  have ht : 0 < -(φ b).re := neg_pos.mpr hn
  let c := (‖b.val‖^2 + 1) / (-(φ b).re * 2)
  have hc : 0 ≤ c := by unfold c; positivity
  have he : c * (-(φ b).re * 2) = ‖b.val‖^2 + 1 := div_mul_cancel₀ _ (by positivity)
  have ha := (R.contractive φ ((c:ℂ) • 1 - b)).trans (bound b.val h hc)
  rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one] at ha
  have hk := pow_le_pow_left₀ (norm_nonneg _) ha 2
  rw [Real.sq_sqrt (by positivity),Complex.sq_norm,Complex.normSq_apply] at hk
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im] at hk
  nlinarith [sq_nonneg (φ b).re,sq_nonneg (φ b).im]

end Rep
end ChargeLimit.Spectral
