import ChargeLimit.Translations

/-! A differentiable character on a translation axis. -/
noncomputable section
open Complex
namespace ChargeLimit.Spectral

lemma const_ode {g : ℝ → ℂ} {d : ℂ} (h₀ : g 0 = 1)
    (hd : ∀ t : ℝ, HasDerivAt g (d * g t) t) (t : ℝ) :
    g t = exp (d*t) := by
  let F (s : ℝ) := g s * exp (-(d*s))
  have he (s : ℝ) : HasDerivAt F 0 s := by
    have h₁ : HasDerivAt (fun u : ℝ => exp (-(d*u))) (exp (-(d*s)) * (-d)) s := by
      simpa using (((hasDerivAt_id' s).ofReal_comp).const_mul d).neg.cexp
    have hh := (hd s).mul h₁
    rw [show d * g s * exp (-(d*s)) + g s * (exp (-(d*s)) * -d) = 0 by ring] at hh
    exact hh
  have hf := is_const_of_deriv_eq_zero (fun s => (he s).differentiableAt)
    (fun s => (he s).deriv) t 0
  simp only [F,h₀,ofReal_zero,mul_zero,inv_one,exp_zero,one_mul,exp_neg] at hf
  exact (mul_inv_eq_one₀ (exp_ne_zero _)).mp hf

lemma exponential {g : ℝ → ℂ} {d : ℂ} (h₀ : g 0 = 1)
    (ha : ∀ x y, g (x+y) = g x * g y)
    (hu : ∀ t, g t * star (g t) = 1) (hd : HasDerivAt g d 0) :
    ∃ p : ℝ, d = I*p ∧ ∀ t : ℝ, g t = exp (I*p*t) := by
  have he (t : ℝ) : g t = exp (d*t) := by
    apply const_ode h₀ _ t
    intro s
    have hk : HasDerivAt g d (s-s) := by rwa [sub_self]
    have hf := (hk.mul_const (g s)).scomp (h:=fun x => x - s) s ((hasDerivAt_id' s).sub_const s)
    simpa only [Function.comp_def,← ha,sub_add_cancel,one_smul] using hf
  have hn : ‖g 1‖ = 1 := by
    have h := congrArg norm (hu 1)
    rw [norm_mul,norm_star,norm_one] at h
    nlinarith [norm_nonneg (g 1)]
  rw [he,ofReal_one,mul_one,norm_exp,Real.exp_eq_one_iff] at hn
  have hv : d = I*d.im := by apply Complex.ext <;> simp [hn]
  exact ⟨d.im,hv,fun t => (he t).trans (by rw [← hv])⟩

end ChargeLimit.Spectral
