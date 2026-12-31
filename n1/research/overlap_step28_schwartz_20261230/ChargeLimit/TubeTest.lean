import ChargeLimit.DampedJets
import ChargeLimit.TubePhase

/-! Cut exponentials vary continuously in the full Schwartz topology
throughout a fixed open neighborhood of the tube point. -/
noncomputable section
open Paper Filter Set SchwartzKernel
open scoped ContDiff Topology SchwartzMap Real InnerProductSpace
namespace ChargeLimit.Tubes
open Ordered
variable {k : ℕ} {δ : ℝ} {y : Bundle k} {z : ComplexPoints k}

def zone (y : Bundle k) (δ : ℝ) : Set (ComplexPoints k) :=
  {z | ‖imaginary z - y‖ < δ/2}

lemma zone_open (y : Bundle k) (δ : ℝ) : IsOpen (zone y δ) :=
  isOpen_lt ((imaginary_continuous k).sub continuous_const).norm continuous_const

lemma center_mem (z : ComplexPoints k) (hδ : 0 < δ) : z ∈ zone (imaginary z) δ := by
  simpa [zone] using half_pos hδ

lemma zone_damped (hδ : 0 < δ) (hz : z ∈ zone y δ) :
    Damped (cutoff y δ) (exponent k z) (2*π*(2+δ)) (π*δ) := by
  intro x hx
  rw [exponent_real]
  have h := mul_le_mul_of_nonneg_left (local_damping hδ hx hz) (show 0 ≤ 2*π by positivity)
  linarith

open Classical in
def localTest (y : Bundle k) (δ : ℝ) (z : ComplexPoints k) : 𝓢(Bundle k,ℂ) :=
  if h : 0 < δ ∧ z ∈ zone y δ then
    dampedTest (cutoff_growth y δ) (exponent k z) (zone_damped h.1 h.2) (mul_pos Real.pi_pos h.1)
  else 0

lemma localTest_apply (hδ : 0 < δ) (hz : z ∈ zone y δ) (x : Bundle k) :
    localTest y δ z x = cutoff y δ x * Complex.exp (exponent k z x) := by
  rw [localTest,dif_pos ⟨hδ,hz⟩]
  rfl

theorem localTest_continuous (y : Bundle k) (hδ : 0 < δ) :
    ContinuousOn (localTest y δ) (zone y δ) := by
  rw [continuousOn_iff_continuous_restrict]
  let S := zone y δ
  have he (z : ↥S) : ⇑(localTest y δ z) = fun x =>
      cutoff y δ x * Complex.exp (exponent k z x) := funext (localTest_apply hδ z.property)
  apply continuous_decay
  · intro n
    let Γ (a : ComplexPoints k × Bundle k) := cutoff y δ a.2 * Complex.exp (exponent k a.1 a.2)
    have hg : ContDiff ℝ ∞ Γ :=
      ((cutoff_growth y δ).1.comp contDiff_snd).mul (phase_smooth k).cexp
    simp only [Set.restrict_apply,jetAt,he]
    have hh : Continuous (fun p : ↥S × Bundle k => (p.1.val,p.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    simpa only [Function.comp_def,Γ] using (slice_continuous Γ hg n).comp hh
  · intro a m n
    let R := ‖exponent k a.val‖+1
    have hr : 1 ≤ R := le_add_of_nonneg_left (norm_nonneg _)
    obtain ⟨M,hM⟩ := uniform_schwartz (cutoff_growth y δ) (2*π*(2+δ))
      (mul_pos Real.pi_pos hδ) hr m n
    have hn : ∀ᶠ b : ↥S in 𝓝 a, ‖exponent k b.val‖ < R :=
      ((exponent k).continuous.comp continuous_subtype_val).norm.continuousAt.eventually_lt
        continuousAt_const (lt_add_one _)
    refine ⟨M,?_⟩
    filter_upwards [hn] with b hb x
    simp only [Set.restrict_apply,jetAt,he]
    change ‖exponent k b.val‖ < R at hb
    exact hM _ hb.le (zone_damped hδ b.property) x

end ChargeLimit.Tubes
