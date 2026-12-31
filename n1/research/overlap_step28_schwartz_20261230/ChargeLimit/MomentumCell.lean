import ChargeLimit.Numerical
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! A separating Fourier test for each violated numerical half-space.
Both the metric signs and the conversion between cycles and radians
are needed to match the target transform. -/
noncomputable section
open Paper MeasureTheory Complex FourierTransform Metric
open scoped SchwartzMap FourierTransform InnerProductSpace
namespace ChargeLimit.Spectral

def freq (p : Fin 4 → ℝ) : X := WithLp.toLp 2 fun i => metric i * p i / (2*Real.pi)

lemma phase_freq (p : Fin 4 → ℝ) (x : X) : 2 * Real.pi * ⟪x,freq p⟫_ℝ = lorentzForm p x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change 2 * Real.pi * (metric i * p i / (2*Real.pi) * star (x i)) = _
  rw [star_trivial]
  field_simp [Real.pi_ne_zero]

lemma fourier_phase (g : Test) (p : Fin 4 → ℝ) :
    (∫ x : X, exp (I * lorentzForm p x) * (𝓕 g : Test) x) = g (freq p) := by
  have he : 𝓕⁻ (⇑(𝓕 g : Test)) (freq p) = g (freq p) := by
    rw [← SchwartzMap.fourierInv_coe,fourierInv_fourier_eq]
  rw [Real.fourierInv_eq'] at he
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) he
  dsimp only
  rw [smul_eq_mul,phase_freq]
  ring_nf

def plane (q : Fin 4 → ℂ) (x : X) := (∑ i, q i * ((2*Real.pi*x i:ℝ):ℂ)).re

lemma plane_val (q : Fin 4 → ℂ) (p : Fin 4 → ℝ) :
    plane q (freq p) = (weight q p).re := by
  unfold plane weight
  apply congrArg
  refine Finset.sum_congr rfl fun i _ => ?_
  change q i * ((2 * Real.pi * (metric i * p i / (2 * Real.pi)):ℝ):ℂ) = _
  rw [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]

lemma outside_plane (q : Fin 4 → ℂ) {p : Fin 4 → ℝ} (hp : (weight q p).re < 0) :
    ∃ f : Test, (∫ x : X, exp (I * lorentzForm p x) * f x) = 1 ∧
      ∀ r : Fin 4 → ℝ, 0 ≤ (weight q r).re → (∫ x : X, exp (I * lorentzForm r x) * f x) = 0 := by
  have hc : Continuous (plane q) := by unfold plane; fun_prop
  have ht : plane q (freq p) < 0 := by rw [plane_val]; exact hp
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt hc continuous_const).mem_nhds ht)
  let b : ContDiffBump (freq p) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let g : Test := (b.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨𝓕 g,?_,?_⟩
  · rw [fourier_phase]
    change (b (freq p):ℂ) = 1
    rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le),ofReal_one]
  · intro r hr
    rw [fourier_phase]
    change (b (freq r):ℂ) = 0
    rw [b.zero_of_le_dist,ofReal_zero]
    by_contra! he
    have hi : plane q (freq r) < 0 := hd (mem_ball.mpr he)
    rw [plane_val] at hi
    exact hr.not_gt hi

end ChargeLimit.Spectral
