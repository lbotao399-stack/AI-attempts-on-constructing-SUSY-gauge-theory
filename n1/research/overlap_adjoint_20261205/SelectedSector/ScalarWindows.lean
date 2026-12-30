import SelectedSector.SineWindow

/-! Approximate at the moving argument itself. Pointwise convergence
of polynomials at a fixed input would not justify this substitution. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

theorem moving_polynomials (a : ℕ → ℝ → ℝ) (ha : ∀ n, Continuous (a n))
    (hb : ∀ n x, a n x ∈ Icc (0:ℝ) 1) :
    ∃ P : ℕ → Polynomial ℝ, (∀ n, ∀ x ∈ Icc (-1:ℝ) 1, |(P n).eval x| ≤ 2) ∧
      ∀ x z : ℝ, Tendsto (fun n => a n (scaledSine n x)) atTop (𝓝 z) →
        Tendsto (fun n => (P n).eval (Real.sin (1/((n:ℝ)+1)*x))) atTop (𝓝 z) := by
  have ex (n : ℕ) := exists_polynomial_near_of_continuousOn (-1) 1
    (fun t => a n (((n:ℝ)+1)*t)) ((ha n).comp (continuous_const.mul continuous_id)).continuousOn
    (1/((n:ℝ)+1)) (by positivity)
  choose P h using ex
  refine ⟨P,?_,fun x z hz => ?_⟩
  · intro n x hx
    have h₀ := h n x hx
    have h₁ : 1/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
    have h₂ := hb n (((n:ℝ)+1)*x)
    rw [abs_lt] at h₀
    rw [abs_le]
    constructor <;> linarith [h₂.1,h₂.2]
  have ht : Tendsto (fun n => (P n).eval (Real.sin (1/((n:ℝ)+1)*x)) -
      a n (scaledSine n x)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (h n _ ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [sub_add_cancel,zero_add] using ht.add hz

#print axioms XuGap.SelectedSector.moving_polynomials
end XuGap.SelectedSector
