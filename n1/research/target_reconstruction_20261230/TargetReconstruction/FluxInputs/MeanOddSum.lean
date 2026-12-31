import TargetReconstruction.FluxInputs.MeanOddLattice

namespace TargetReconstruction.Flux.MeanOdd
open Finset
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} {ρ B : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The sum of the two squared norms expands with opposite index orders. -/
theorem expansion (x y : Site n → H) :
    ‖∑ a, x a‖ ^ 2 + ‖∑ a, y a‖ ^ 2 =
      ∑ a, ∑ b, (⟪x a, x b⟫_ℂ + ⟪y b, y a⟫_ℂ).re := by
  have h : ⟪∑ a, x a, ∑ a, x a⟫_ℂ + ⟪∑ a, y a, ∑ a, y a⟫_ℂ =
      ∑ a, ∑ b, (⟪x a, x b⟫_ℂ + ⟪y b, y a⟫_ℂ) := by
    rw [sum_inner, sum_inner]
    simp only [inner_sum, sum_add_distrib]
    rw [sum_comm (f := fun a b => ⟪y a, y b⟫_ℂ)]
  have aux (u : H) : (⟪u,u⟫_ℂ).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  simpa only [Complex.add_re, Complex.re_sum, aux] using congrArg Complex.re h

/-- For each fixed site only the nearby terms can contribute. -/
theorem row (hρ : 1 ≤ ρ) (a : Site n) (z : Site n → ℂ)
    (hz : ∀ b, Far ρ a b → z b = 0) (hb : ∀ b, ‖z b‖ ≤ 2 * B ^ 2) :
    ∑ b, (z b).re ≤ (9 * ρ) ^ 3 * (2 * B ^ 2) := by
  classical
  let s := univ.filter fun b => ¬ Far ρ a b
  calc
    _ = ∑ b ∈ s, (z b).re := by
      refine (sum_filter_of_ne ?_).symm
      intro b _ h hfar
      exact h (by rw [hz b hfar, Complex.zero_re])
    _ ≤ ∑ _b ∈ s, 2 * B ^ 2 := sum_le_sum fun b _ => (Complex.re_le_norm _).trans (hb b)
    _ = (s.card : ℝ) * (2 * B ^ 2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (count hρ a) (by positivity)

/-- Cancellation outside a bounded neighborhood controls the unnormalized vector sum. -/
theorem sum_bound (hρ : 1 ≤ ρ) (x y : Site n → H)
    (h : ∀ a b, Far ρ a b → ⟪x a,x b⟫_ℂ + ⟪y b,y a⟫_ℂ = 0)
    (hb : ∀ a, ‖x a‖ ≤ B ∧ ‖y a‖ ≤ B) :
    ‖∑ a, x a‖ ^ 2 ≤ (n : ℝ) ^ 3 * ((9 * ρ) ^ 3 * (2 * B ^ 2)) := by
  refine le_trans (le_add_of_nonneg_right (sq_nonneg ‖∑ a, y a‖)) ?_
  rw [expansion]
  calc
    _ ≤ ∑ _a : Site n, (9 * ρ) ^ 3 * (2 * B ^ 2) := by
      refine sum_le_sum fun a _ => row hρ a _ (h a) ?_
      intro b
      have hB := (norm_nonneg _).trans (hb a).1
      have aux (u v : H) (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) : ‖⟪u,v⟫_ℂ‖ ≤ B ^ 2 := by
        rw [sq]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul hu hv (norm_nonneg _) hB)
      rw [two_mul]
      exact (norm_add_le _ _).trans (add_le_add (aux _ _ (hb a).1 (hb b).1)
        (aux _ _ (hb b).2 (hb a).2))
    _ = _ := by simp [Site]

/-- Normalizing the cubic sum gives the third power of the ratio of lengths. -/
theorem normalize (hn : 1 ≤ n) (x : Site n → H) (C P : ℝ)
    (h : ‖∑ a, x a‖ ^ 2 ≤ (n : ℝ) ^ 3 * ((9 * ρ) ^ 3 * (2 * (C * P) ^ 2))) :
    ‖((n : ℂ) ^ 3)⁻¹ • ∑ a, x a‖ ^ 2 ≤
      (2 * 9 ^ 3 * C ^ 2) * (ρ / n) ^ 3 * P ^ 2 := by
  rw [norm_smul, norm_inv, norm_pow, Complex.norm_natCast, mul_pow]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

end
end TargetReconstruction.Flux.MeanOdd
