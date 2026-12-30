import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace DotD12Spectral

/-- The absolute sinc factor in the rectangular spacetime average
tends to zero along increasing integer scale at a nonzero frequency. -/
theorem abs_sinc_scaled_zero (p : ℝ) (hp : p ≠ 0) :
    Tendsto (fun n : ℕ => |Real.sinc ((n : ℝ) * p)|) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpa : 0 < |p| := abs_pos.2 hp
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (1 / (ε * |p|)))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := lt_of_lt_of_le (lt_trans zero_lt_one ((le_max_left _ _).trans_lt hN)) hn'
  have hnp : (n : ℝ) * p ≠ 0 := mul_ne_zero hpos.ne' hp
  rw [Real.dist_eq, sub_zero, abs_abs, Real.sinc_of_ne_zero hnp, abs_div, abs_mul,
    abs_of_pos hpos, div_lt_iff₀ (mul_pos hpos hpa)]
  have hbig : 1 / (ε * |p|) < (n : ℝ) :=
    lt_of_lt_of_le ((le_max_right _ _).trans_lt hN) hn'
  have hbig' := (div_lt_iff₀ (mul_pos hε hpa)).1 hbig
  calc
    |Real.sin ((n : ℝ) * p)| ≤ 1 := Real.abs_sin_le_one _
    _ < (n : ℝ) * (ε * |p|) := hbig'
    _ = ε * ((n : ℝ) * |p|) := by ring

/-- Product of the four sinc magnitudes (with the rectangular box phase
omitted, since that phase has modulus one). -/
noncomputable def amplitude (n : ℕ) (p : Fin 4 → ℝ) : ℝ :=
  ∏ i, |Real.sinc ((n : ℝ) * p i)|

theorem amplitude_range (n : ℕ) (p : Fin 4 → ℝ) :
    0 ≤ amplitude n p ∧ amplitude n p ≤ 1 := by
  unfold amplitude
  exact ⟨Finset.prod_nonneg (fun _ _ => abs_nonneg _),
    Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_sinc_le_one _)⟩

theorem amplitude_zero (n : ℕ) : amplitude n 0 = 1 := by
  simp [amplitude]

/-- Pointwise decay everywhere except the joint zero frequency. -/
theorem amplitude_limit (p : Fin 4 → ℝ) (hp : p ≠ 0) :
    Tendsto (fun n => amplitude n p) atTop (𝓝 0) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! h
    apply hp
    funext j
    exact h j
  have hle : ∀ n, amplitude n p ≤ |Real.sinc ((n : ℝ) * p i)| := by
    intro n
    unfold amplitude
    calc
      (∏ j, |Real.sinc ((n : ℝ) * p j)|) ≤
        ∏ j : Fin 4, if j = i then |Real.sinc ((n : ℝ) * p i)| else 1 := by
          apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
          intro j _
          by_cases hj : j = i
          · simp [hj]
          · simpa [hj] using Real.abs_sinc_le_one ((n : ℝ) * p j)
      _ = _ := by simp
  exact squeeze_zero (fun n => (amplitude_range n p).1) hle (abs_sinc_scaled_zero (p i) hi)

/-- For the original finite spectral measure the normalized rectangular
average tends in squared norm to the zero-frequency projector.
The actual box coefficient can include any unit-modulus phase. -/
theorem spectral_l2_limit (ν : Measure (Fin 4 → ℝ)) [IsFiniteMeasure ν]
    (m : ℕ → (Fin 4 → ℝ) → ℂ) (hmeas : ∀ n, Measurable (m n))
    (hzero : ∀ n, m n 0 = 1) (hamp : ∀ n p, ‖m n p‖ ≤ amplitude n p) :
    Tendsto (fun n => ∫ p, ‖m n p - ({0} : Set (Fin 4 → ℝ)).indicator
      (fun _ => (1 : ℂ)) p‖ ^ 2 ∂ν) atTop (𝓝 0) := by
  classical
  let f : ℕ → (Fin 4 → ℝ) → ℝ := fun n p =>
    ‖m n p - ({0} : Set (Fin 4 → ℝ)).indicator (fun _ => (1 : ℂ)) p‖ ^ 2
  have hmeas' : ∀ n, Measurable (f n) := by
    intro n
    exact ((hmeas n).sub (measurable_const.indicator (measurableSet_singleton _))).norm.pow_const _
  have hb : ∀ n p, ‖f n p‖ ≤ (1 : ℝ) := by
    intro n p
    by_cases hp : p = 0
    · subst p
      simp [f, hzero]
    · have h := (hamp n p).trans (amplitude_range n p).2
      have hnot : p ∉ ({0} : Set (Fin 4 → ℝ)) := by simpa using hp
      change ‖‖m n p - ({0} : Set (Fin 4 → ℝ)).indicator (fun _ => (1 : ℂ)) p‖ ^ 2‖ ≤ 1
      rw [Set.indicator_of_notMem hnot, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (m n p)]
  have him : ∀ p, Tendsto (fun n => f n p) atTop (𝓝 0) := by
    intro p
    by_cases hp : p = 0
    · subst p
      simp [f, hzero]
    · have hm := squeeze_zero (fun n => norm_nonneg (m n p)) (fun n => hamp n p)
        (amplitude_limit p hp)
      have hnot : p ∉ ({0} : Set (Fin 4 → ℝ)) := by simpa using hp
      simp only [f, Set.indicator_of_notMem hnot, sub_zero]
      simpa using hm.pow 2
  have ht := tendsto_integral_of_dominated_convergence (μ := ν) (F := f)
    (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (fun n => (hmeas' n).aestronglyMeasurable) (integrable_const 1)
    (fun n => ae_of_all _ (hb n)) (ae_of_all _ him)
  simpa only [integral_zero, f] using ht

end DotD12Spectral
#print axioms DotD12Spectral.abs_sinc_scaled_zero
#print axioms DotD12Spectral.amplitude_range
#print axioms DotD12Spectral.amplitude_limit
#print axioms DotD12Spectral.spectral_l2_limit

namespace DotD12Spectral

variable {H : Type*} [NormedAddCommGroup H]

/-- The squared-norm spectral identity for the actual joint resolution
turns dominated convergence into strong operator convergence on each
original vector. No interchange of operator norm and scalar limit. -/
theorem strong_from_spectral_read
    (ν : Measure (Fin 4 → ℝ)) [IsFiniteMeasure ν]
    (m : ℕ → (Fin 4 → ℝ) → ℂ) (hmeas : ∀ n, Measurable (m n))
    (hzero : ∀ n, m n 0 = 1) (hamp : ∀ n p, ‖m n p‖ ≤ amplitude n p)
    (v : ℕ → H) (v0 : H)
    (hread : ∀ n, ‖v n - v0‖ ^ 2 =
      ∫ p, ‖m n p - ({0} : Set (Fin 4 → ℝ)).indicator
        (fun _ => (1 : ℂ)) p‖ ^ 2 ∂ν) :
    Tendsto v atTop (𝓝 v0) := by
  have h := spectral_l2_limit ν m hmeas hzero hamp
  have hs : Tendsto (fun n => ‖v n - v0‖ ^ 2) atTop (𝓝 0) := by
    convert h using 1
    funext n
    exact hread n
  have hn : Tendsto (fun n => ‖v n - v0‖) atTop (𝓝 0) := by
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hs
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hsq
  exact tendsto_iff_norm_sub_tendsto_zero.2 hn

end DotD12Spectral
#print axioms DotD12Spectral.strong_from_spectral_read
