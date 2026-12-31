import ChargeLimit.CompactPhase

/-! A compact smooth annular multiplier evaluated at t times the
frequency has arbitrary power decay on a fixed Schwartz function.
Factoring out a power of the squared norm avoids derivative losses. -/
noncomputable section
open Filter Set Complex
open scoped Topology SchwartzMap ContDiff
namespace ChargeLimit.Heat
open Tubes

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def weight (m : ℕ) (x : V) := ((‖x‖ ^ 2 : ℝ) : ℂ)^m

lemma weight_growth (m : ℕ) : Function.HasTemperateGrowth (weight (V:=V) m) :=
  (ofRealCLM.hasTemperateGrowth.comp (Function.hasTemperateGrowth_norm_sq V)).pow m

lemma weight_scale (m : ℕ) (t : ℝ) (x : V) :
    weight m (t • x) = (t:ℂ)^(2*m) * weight m x := by
  rw [weight,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,ofReal_mul,ofReal_pow,mul_pow,pow_mul]
  rfl

omit [InnerProductSpace ℝ V] in
lemma weight_ne {x : V} (hx : x ≠ 0) (m : ℕ) : weight m x ≠ 0 :=
  pow_ne_zero _ (ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)))

lemma annular_factor {f : 𝓢(V,ℂ)} (hf : HasCompactSupport (⇑f))
    (hz : ∀ᶠ x in 𝓝 (0:V), f x = 0) (m : ℕ) :
    ∃ g : 𝓢(V,ℂ), ∀ x, f x = g x * weight m x := by
  let u : V → ℂ := fun x => f x * (weight m x)⁻¹
  have hc : HasCompactSupport u := hf.mul_right
  have hd : ContDiff ℝ ∞ u := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      simp only [u,hy,zero_mul]
    exact (f.smooth ⊤).contDiffAt.mul
      ((weight_growth m).1.contDiffAt.inv (weight_ne hx m))
  refine ⟨hc.toSchwartzMap hd,fun x => ?_⟩
  change f x = u x * weight m x
  by_cases hx : x = 0
  · subst x; simp [u,hz.self_of_nhds]
  dsimp only [u]
  rw [mul_assoc,inv_mul_cancel₀ (weight_ne hx m),mul_one]

variable [FiniteDimensional ℝ V]

theorem annular_decay {f : 𝓢(V,ℂ)} (hf : HasCompactSupport (⇑f))
    (hz : ∀ᶠ x in 𝓝 (0:V), f x = 0) (m : ℕ) (φ : 𝓢(V,ℂ)) :
    ∃ a : ℝ → 𝓢(V,ℂ), Continuous a ∧ ∀ t : ℝ, radial f φ t = (t:ℂ)^(2*m) • a t := by
  obtain ⟨g,hg⟩ := annular_factor hf hz m
  let ψ := SchwartzMap.smulLeftCLM ℂ (weight m) φ
  refine ⟨radial g ψ,continuous_radial g ψ,fun t => ?_⟩
  ext x
  rw [radial_apply,hg,weight_scale,smul_apply,radial_apply]
  have he : ψ x = weight m x * φ x :=
    SchwartzMap.smulLeftCLM_apply_apply (weight_growth m) _ _
  rw [he,smul_eq_mul]
  ring

end ChargeLimit.Heat
