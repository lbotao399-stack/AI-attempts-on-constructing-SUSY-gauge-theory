import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# From the signed terminal reading to a positive normalized pair

Only the total marginal after the hidden variables have been integrated
has to be nonnegative away from the chosen patch.
-/
noncomputable section
open Filter Topology Set MeasureTheory
namespace XuGap
variable {G β : Type} [MeasurableSpace G] {μ : Measure G} [IsFiniteMeasure μ]
    {p : Filter β} {A : Set G} {P : β → ℂ} {ξ : ℂ} {c Z : ℝ}

theorem magnetic_integral {F : G → ℝ} (h : Integrable F μ)
    (a : MeasurableSet A) (k : ∀ᵐ z ∂μ, 0 ≤ F z)
    (w : ∀ z ∈ A, c ≤ F z) :
    μ.real A * c ≤ ∫ z, F z ∂μ := by
  have i := ((integrable_const c : Integrable (fun _ : G => c) μ).indicator a)
  have u : A.indicator (fun _ : G => c) ≤ᶠ[ae μ] F := by
    filter_upwards [k] with z hz
    by_cases b : z ∈ A
    · rw [indicator_of_mem b]
      exact w z b
    · rw [indicator_of_not_mem b]
      exact hz
  have t := integral_mono_ae i h u
  rwa [integral_indicator a,setIntegral_const,smul_eq_mul] at t

structure MagneticIntegralPatch (p : Filter β) (μ : Measure G) (A : Set G)
    (c Z : ℝ) (P : β → ℂ) : Prop where
  measurable : MeasurableSet A
  mass : 0 < μ.real A
  floor : 0 < c
  cap : 0 < Z
  readings : ∀ᶠ n in p, ∃ F : G → ℝ, ∃ d : ℝ, Integrable F μ ∧
    (∀ᵐ z ∂μ, 0 ≤ F z) ∧ (∀ z ∈ A, c ≤ F z) ∧
    0 < d ∧ d ≤ Z ∧ P n = (↑((∫ z, F z ∂μ) / d) : ℂ)

theorem MagneticIntegralPatch.lower (a : MagneticIntegralPatch p μ A c Z P) :
    ∀ᶠ n in p, μ.real A * c / Z ≤ (P n).re ∧ (P n).im = 0 := by
  filter_upwards [a.readings] with n hn
  obtain ⟨F,d,hf,k,w,hd,hu,r⟩ := hn
  rw [r,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨(div_le_div_of_nonneg_left (mul_pos a.mass a.floor).le hd hu).trans
    (div_le_div_of_nonneg_right (magnetic_integral hf a.measurable k w) hd.le),rfl⟩

theorem MagneticIntegralPatch.positive [p.NeBot] (a : MagneticIntegralPatch p μ A c Z P)
    (h : Tendsto P p (𝓝 ξ)) :
    0 < ξ.re ∧ ξ.im = 0 ∧ μ.real A * c / Z ≤ ξ.re := by
  have b : μ.real A * c / Z ≤ ξ.re :=
    ge_of_tendsto ((Complex.continuous_re.tendsto _).comp h)
      (a.lower.mono fun _ hn => hn.1)
  have i : ξ.im = 0 := tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp h)
    (tendsto_const_nhds.congr' (a.lower.mono fun _ hn => hn.2.symm))
  exact ⟨(div_pos (mul_pos a.mass a.floor) a.cap).trans_le b,i,b⟩

#print axioms XuGap.magnetic_integral
#print axioms XuGap.MagneticIntegralPatch.lower
#print axioms XuGap.MagneticIntegralPatch.positive
end XuGap
