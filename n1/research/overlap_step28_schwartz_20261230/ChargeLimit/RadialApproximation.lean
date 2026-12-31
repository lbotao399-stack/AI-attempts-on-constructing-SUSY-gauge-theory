import ChargeLimit.UniformMultiplier
import ChargeLimit.WaveIntegral

/-! Multiplication by a fixed compactly supported cutoff evaluated at
t x converges to the identity in Schwartz topology as t tends to zero. -/
noncomputable section
open Filter SchwartzKernel
open scoped ContDiff SchwartzMap Topology
namespace ChargeLimit.Tubes

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def radial (g f : 𝓢(V,ℂ)) (t : ℝ) : 𝓢(V,ℂ) :=
  multiplier (t • ContinuousLinearMap.id ℝ V) g f

lemma radial_apply (g f : 𝓢(V,ℂ)) (t : ℝ) (x : V) : radial g f t x = g (t • x) * f x :=
  mult_apply _ _ _ _

lemma radial_bound (g : 𝓢(V,ℂ)) (a : ℝ) (n : ℕ) :
    ∀ᶠ t in 𝓝 a, JetBound (fun x => g (t • x)) n 0 (sn n g * (‖a‖+1)^n) := by
  filter_upwards [(continuous_norm.continuousAt (x:=a)).eventually_lt
    continuousAt_const (lt_add_one _)] with t ht i hi x
  let L : V →L[ℝ] V := t • ContinuousLinearMap.id ℝ V
  have hl : ‖L‖ ≤ ‖a‖+1 := by
    rw [show L = _ from rfl,norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans ht.le
  change ‖iteratedFDeriv ℝ i (⇑g ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (g.smooth ⊤) x (by exact_mod_cast le_top),pow_zero,mul_one]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul (norm_iteratedFDeriv_le_sn hi g _)
    ((pow_le_pow_left₀ (norm_nonneg _) hl i).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (norm_nonneg _)) hi))
    (by positivity) (sn_nonneg _ _)

lemma radial_compact {g : 𝓢(V,ℂ)} (hg : HasCompactSupport (⇑g)) (f : 𝓢(V,ℂ))
    {t : ℝ} (ht : t ≠ 0) : HasCompactSupport (⇑(radial g f t)) := by
  rw [show ⇑(radial g f t) = (⇑g ∘ Homeomorph.smulOfNeZero t ht) * ⇑f from
    funext (radial_apply g f t)]
  exact (hg.comp_homeomorph _).mul_right

variable [FiniteDimensional ℝ V]

lemma continuous_radial (g f : 𝓢(V,ℂ)) : Continuous (radial g f) := by
  have hs : ContDiff ℝ ∞ (fun z : ℝ × V => g (z.1 • z.2)) :=
    (g.smooth ⊤).comp (contDiff_fst.smul contDiff_snd)
  apply continuous_multiplied f _ id continuous_id _ hs (radial_apply g f)
  exact fun a n => ⟨0,_,mul_nonneg (sn_nonneg n g) (by positivity),radial_bound g a n⟩

theorem radial_limit {g : 𝓢(V,ℂ)} (hg : g 0 = 1) (f : 𝓢(V,ℂ)) :
    Tendsto (radial g f) (𝓝[>] 0) (𝓝 f) := by
  have he : radial g f 0 = f := by ext; rw [radial_apply,zero_smul,hg,one_mul]
  have ht := (continuous_radial g f).continuousWithinAt (x:=0) (s:=Set.Ioi 0)
  unfold ContinuousWithinAt at ht
  rwa [he] at ht

end ChargeLimit.Tubes
