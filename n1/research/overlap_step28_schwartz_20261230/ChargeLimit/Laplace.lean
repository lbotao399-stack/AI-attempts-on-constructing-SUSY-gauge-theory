import ChargeLimit.Resolvent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! Positive frequencies annihilate a density. Integrating them with
an exponentially decaying weight gives a vanishing Cauchy transform. -/
noncomputable section
open MeasureTheory Complex Set
namespace ChargeLimit.Spectrum

def orthogonal (g : ℝ → ℂ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → (∫ t : ℝ, g t * exp (I * (p:ℂ) * t)) = 0

variable {g : ℝ → ℂ} {z : ℂ}

def wave (g : ℝ → ℂ) (z : ℂ) (t u : ℝ) :=
  g t * exp (((t:ℂ)-z) * I * (u:ℂ))

lemma wave_re (z : ℂ) (t : ℝ) : (((t:ℂ)-z) * I).re = z.im := by simp

lemma wave_norm (g : ℝ → ℂ) (z : ℂ) (t u : ℝ) :
    ‖wave g z t u‖ = ‖g t‖ * Real.exp (z.im * u) := by
  rw [wave,norm_mul,norm_exp,Complex.mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,wave_re]

lemma wave_integrable (hc : Continuous g) (hi : Integrable g) (hz : z.im < 0) :
    Integrable (Function.uncurry (wave g z)) (volume.prod (volume.restrict (Ioi 0))) := by
  have hn := hi.norm.mul_prod (integrableOn_exp_mul_Ioi hz 0)
  refine hn.mono' ?_ (Filter.Eventually.of_forall fun x => (wave_norm g z x.1 x.2).le)
  have he : Continuous (Function.uncurry (wave g z)) := by unfold Function.uncurry wave; fun_prop
  exact he.aestronglyMeasurable

lemma laplace (g : ℝ → ℂ) (hz : z.im < 0) (t : ℝ) :
    (∫ u : ℝ in Ioi 0, wave g z t u) = I * (g t / ((t:ℂ)-z)) := by
  have ha : (((t:ℂ)-z) * I).re < 0 := by rw [wave_re]; exact hz
  rw [show wave g z t = (fun u : ℝ => g t * exp (((t:ℂ)-z)*I*u)) from rfl,
    integral_const_mul,integral_exp_mul_complex_Ioi ha]
  simp only [ofReal_zero,mul_zero,exp_zero,div_mul_eq_div_div,Complex.div_I]
  ring

lemma spectral_zero (h : orthogonal g) (z : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ t : ℝ, wave g z t u) = 0 := by
  have he (t : ℝ) :
      wave g z t u = g t * exp (I * (u:ℂ) * t) * exp (-z * I * u) := by
    rw [wave,show ((t:ℂ)-z)*I*u = I*u*t + -z*I*u by ring,exp_add,← mul_assoc]
  simp_rw [he]
  rw [integral_mul_const,h u hu,zero_mul]

theorem lower (hc : Continuous g) (hi : Integrable g) (h : orthogonal g)
    (z : ℂ) (hz : z.im < 0) : cauchy g z = 0 := by
  have he := integral_integral_swap (wave_integrable hc hi hz)
  simp_rw [laplace g hz] at he
  rw [integral_const_mul] at he
  have ht : (∫ u : ℝ in Ioi 0, ∫ t : ℝ, wave g z t u) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact spectral_zero h z (le_of_lt hu)
  exact (mul_eq_zero.mp (he.trans ht)).resolve_left I_ne_zero

end ChargeLimit.Spectrum
