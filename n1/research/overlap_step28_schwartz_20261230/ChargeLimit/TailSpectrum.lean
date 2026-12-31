import ChargeLimit.TailCoordinates
import ChargeLimit.WaveIntegral
import ChargeLimit.MomentumCell

/-! Translate each suffix and convert the article's spectral
condition in radians into a frequency restriction in cycles. At cut
zero use exact vacuum invariance, giving the stronger singleton. -/
noncomputable section
open Paper MeasureTheory Filter Complex FourierTransform
open scoped FourierTransform SchwartzMap InnerProductSpace
namespace ChargeLimit.Tubes
open Physical Ordered GNS Spectral

def allowed (n : ℕ) : Set X :=
  {x | (n = 0 → x = 0) ∧ 0 ≤ x 3 ∧ 0 ≤ lorentzForm x x}

lemma zero_allowed (n : ℕ) : (0:X) ∈ allowed n := by
  simp [allowed,lorentzForm]

lemma allowed_closed (n : ℕ) : IsClosed (allowed n) := by
  have h : IsClosed {x : X | n = 0 → x = 0} := by
    by_cases he : n = 0 <;> simp [he]
  have hq : Continuous (fun x : X => lorentzForm x x) := by
    unfold lorentzForm
    fun_prop
  exact h.inter ((isClosed_le continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3)).inter (isClosed_le continuous_const hq))

lemma freq_allowed {n : ℕ} (hn : n ≠ 0) {p : Fin 4 → ℝ}
    (ht : 0 ≤ p 3) (hp : 0 ≤ lorentzForm p p) : freq p ∈ allowed n := by
  refine ⟨fun he => (hn he).elim,?_,?_⟩
  · change 0 ≤ metric 3 * p 3 / (2*Real.pi)
    rw [metric,if_pos rfl,one_mul]
    positivity
  · have he : lorentzForm (freq p) (freq p) = lorentzForm p p / (2*Real.pi)^2 := by
      rw [lorentzForm,lorentzForm,Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      change metric i * (metric i * p i / (2*Real.pi)) * (metric i * p i / (2*Real.pi)) = _
      unfold metric
      split <;> ring
    rw [he]
    positivity

variable {k n : ℕ} {T : QuantumTheory} (W : SectorBase T)

lemma shift_scalar (w : Word) (a : X) :
    vacuumNumber (kinBase W) (joined a [] w) = vacuumNumber (kinBase W) w := by
  rw [← bra_joined W]
  change ⟪T.vacuum,T.poincare a 1 (vec (kinBase W) w)⟫_ℂ = _
  rw [← W.vacuum_invariant a 1]
  exact (T.poincare a 1).inner_map_map _ _

theorem translated_zero (hs : SpectrumCondition T)
    (l : Fin k → Paper.Field) (f : Fin k → Test) (g : Test) (hg : ∀ x ∈ allowed n, g x = 0) :
    (∫ a, (𝓕 g : Test) a * vacuumNumber (kinBase W) (tuple l (later n a f))) = 0 := by
  obtain ⟨u,v,h0,he⟩ := split_later l f n
  simp_rw [he]
  by_cases hn : n = 0
  · have hz := fourier_phase g 0
    simp only [Pi.zero_apply,lorentzForm,mul_zero,zero_mul,Finset.sum_const_zero,ofReal_zero,
      exp_zero,one_mul] at hz
    have hf : freq 0 = 0 := by ext; simp [freq]
    rw [hf,hg _ (zero_allowed n)] at hz
    simp_rw [h0 hn,shift_scalar W,integral_mul_const,hz,zero_mul]
  · have hf : 𝓕 g ∈ outside := by
      intro p ht hp
      rw [fourier_phase]
      exact hg _ (freq_allowed hn ht hp)
    have hz := hs (𝓕 g) hf (vec (kinBase W) v)
    have ha := (bra W u).integral_comp_comm
      ((translations W).integrable (𝓕 g) (vec (kinBase W) v))
    simp only [map_smul,smul_eq_mul,bra_joined W] at ha
    rw [ha]
    change bra W u (∫ a, (𝓕 g : Test) a • T.poincare a 1 (vec (kinBase W) v)) = 0
    rw [hz,map_zero]

end ChargeLimit.Tubes
