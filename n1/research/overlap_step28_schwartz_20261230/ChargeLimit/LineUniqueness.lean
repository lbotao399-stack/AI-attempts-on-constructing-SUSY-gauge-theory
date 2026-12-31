import ChargeLimit.Filter
import ChargeLimit.LineIntegral
import ChargeLimit.Uniqueness

/-! Uniqueness at zero for bounded continuous functions with positive
distributional spectrum. Only the multiplier and its positive
modulations are used. -/
noncomputable section
open MeasureTheory Complex Filter
open scoped Topology
namespace ChargeLimit.Spectrum

def modulate (p t : ℝ) := φ t * exp (I * (p:ℂ) * t)

lemma modulate_norm (p t : ℝ) : ‖modulate p t‖ = ‖φ t‖ := by
  rw [modulate,norm_mul,mul_assoc,← ofReal_mul,norm_exp_I_mul_ofReal,mul_one]

lemma modulate_envelope (p : ℝ) : Envelope (modulate p) := by
  have hc : Continuous (modulate p) := φ.continuous.mul (by fun_prop)
  refine ⟨hc,φ.integrable.norm.mono' hc.aestronglyMeasurable ?_,?_⟩
  · exact Eventually.of_forall fun t => (modulate_norm p t).le
  · intro n
    simp_rw [modulate_norm]
    exact φ.integrable_pow_mul volume n

lemma modulate_orthogonal {p : ℝ} (hp : 0 ≤ p) : orthogonal (modulate p) := by
  intro q hq
  have he (t : ℝ) : modulate p t * exp (I*(q:ℂ)*t) = φ t * exp (I * ↑(p+q) * t) := by
    rw [modulate,mul_assoc,← exp_add,ofReal_add,mul_add,add_mul]
  simp_rw [he]
  exact φ_orthogonal _ (add_nonneg hp hq)

/-- Annihilation of rapid densities whose inverse Fourier transforms
vanish on the nonnegative half-axis. -/
def Positive (H : ℝ → ℂ) : Prop :=
  ∀ g, Envelope g → orthogonal g → (∫ t : ℝ, g t * H t) = 0

theorem zero_at_origin {H : ℝ → ℂ} (hc : Continuous H)
    {C : ℝ} (hb : ∀ t, ‖H t‖ ≤ C) (hp : Positive H)
    {x : ℝ} (hx : ∀ᶠ t in 𝓝 x, H t = 0) : H 0 = 0 := by
  let g (t : ℝ) := φ t * H t
  have hg : Continuous g := φ.continuous.mul hc
  have hn (t : ℝ) : ‖g t‖ ≤ ‖φ t‖ * C := by
    unfold g; rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _)
  have hi : Integrable g := (φ.integrable.norm.mul_const C).mono' hg.aestronglyMeasurable (Eventually.of_forall hn)
  have hb' (t : ℝ) : ‖g t‖ ≤ SchwartzMap.seminorm ℂ 0 0 φ * C :=
    (hn t).trans (mul_le_mul_of_nonneg_right (φ.norm_le_seminorm ℂ t)
      ((norm_nonneg _).trans (hb t)))
  have ho : orthogonal g := by
    intro p h
    have he (t : ℝ) : g t * exp (I * (p:ℂ)*t) = modulate p t * H t :=
      mul_right_comm _ _ _
    simp_rw [he]
    exact hp _ (modulate_envelope p) (modulate_orthogonal h)
  have hv : ∀ᶠ t in 𝓝 x, g t = 0 := hx.mono fun t h => by simp [g,h]
  simpa only [g,φ_zero,one_mul] using uniqueness hg hi hb' ho hv 0

end ChargeLimit.Spectrum
