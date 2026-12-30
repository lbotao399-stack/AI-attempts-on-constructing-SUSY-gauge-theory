import TargetReconstruction.Statements

/-!
# The matrix inequalities of the supersymmetry algebra

For every spinor the algebra writes a combination of the momenta as a sum of two squares. These combinations together describe the closed forward
cone. The use of the Gram matrix of the charges follows `n1/research/overlap_spectrum_condition_20261230` by Guo Shaoyang.
-/

namespace TargetReconstruction.Cone
open Complex Paper
open scoped InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem sigma00 (m : Fin 4 → ℂ) : ∑ μ, sigma μ 0 0 * m μ = m 2 + m 3 := by
  rw [Fin.sum_univ_four]
  change 0 * m 0 + 0 * m 1 + 1 * m 2 + (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * m 3 = _
  rw [Matrix.one_apply_eq]
  ring

theorem sigma01 (m : Fin 4 → ℂ) : ∑ μ, sigma μ 0 1 * m μ = m 0 - I * m 1 := by
  rw [Fin.sum_univ_four]
  change 1 * m 0 + -I * m 1 + 0 * m 2 + (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * m 3 = _
  rw [Matrix.one_apply_ne (by decide)]
  ring

theorem sigma10 (m : Fin 4 → ℂ) : ∑ μ, sigma μ 1 0 * m μ = m 0 + I * m 1 := by
  rw [Fin.sum_univ_four]
  change 1 * m 0 + I * m 1 + 0 * m 2 + (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * m 3 = _
  rw [Matrix.one_apply_ne (by decide)]
  ring

theorem sigma11 (m : Fin 4 → ℂ) : ∑ μ, sigma μ 1 1 * m μ = -m 2 + m 3 := by
  rw [Fin.sum_univ_four]
  change 0 * m 0 + 0 * m 1 + -1 * m 2 + (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * m 3 = _
  rw [Matrix.one_apply_eq]
  ring

/-- The combination of the momenta that belongs to the spinor `(x + i y, s)` is a sum of two squares. -/
theorem form_nonneg (m : Fin 4 → ℂ) (a q : Fin 2 → H)
    (h : ∀ α β, ⟪a α, a β⟫_ℂ + ⟪q β, q α⟫_ℂ = 2 * ∑ μ, sigma μ α β * m μ) (x y s : ℝ) :
    0 ≤ (2 * x * s * m 0 - 2 * y * s * m 1 + (x ^ 2 + y ^ 2 - s ^ 2) * m 2 + (x ^ 2 + y ^ 2 + s ^ 2) * m 3 : ℂ).re := by
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  rw [sigma00] at h00
  rw [sigma01] at h01
  rw [sigma10] at h10
  rw [sigma11] at h11
  set v : H := ((x : ℂ) + y * I) • a 0 + (s : ℂ) • a 1 with hv
  set w : H := ((x : ℂ) - y * I) • q 0 + (s : ℂ) • q 1 with hw
  have e : ⟪v, v⟫_ℂ + ⟪w, w⟫_ℂ =
      2 * (2 * x * s * m 0 - 2 * y * s * m 1 + (x ^ 2 + y ^ 2 - s ^ 2) * m 2 + (x ^ 2 + y ^ 2 + s ^ 2) * m 3 : ℂ) := by
    rw [hv, hw]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_add, map_sub, map_mul, conj_ofReal, conj_I]
    linear_combination ((x : ℂ) - y * I) * (x + y * I) * h00 + ((x : ℂ) - y * I) * s * h01 + (s : ℂ) * (x + y * I) * h10 +
      (s : ℂ) * s * h11 + (4 * s * y * m 1 - 2 * y ^ 2 * (m 2 + m 3)) * I_sq
  have r := congrArg Complex.re e
  have pv : 0 ≤ (⟪v, v⟫_ℂ).re := inner_self_nonneg (𝕜 := ℂ)
  have pw : 0 ≤ (⟪w, w⟫_ℂ).re := inner_self_nonneg (𝕜 := ℂ)
  have two : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
  rw [two, Complex.add_re] at r
  linarith

/-- The inequalities for all spinors give the closed forward cone. -/
theorem cone_real {e0 e1 e2 e3 : ℝ}
    (h : ∀ x y s : ℝ, 0 ≤ 2 * x * s * e0 - 2 * y * s * e1 + (x ^ 2 + y ^ 2 - s ^ 2) * e2 + (x ^ 2 + y ^ 2 + s ^ 2) * e3) :
    0 ≤ e3 ∧ e0 ^ 2 + e1 ^ 2 + e2 ^ 2 ≤ e3 ^ 2 := by
  have hA := h 1 0 0
  have hD := h 0 0 1
  norm_num at hA hD
  refine ⟨by linarith, ?_⟩
  have hA' : 0 ≤ e3 + e2 := by linarith
  suffices k : e0 ^ 2 + e1 ^ 2 ≤ (e3 + e2) * (e3 - e2) by nlinarith
  rcases hA'.eq_or_lt with z | z
  · rw [← z, zero_mul]
    by_contra! q
    have t := h (-((e3 - e2 + 1) / (2 * (e0 ^ 2 + e1 ^ 2))) * e0) ((e3 - e2 + 1) / (2 * (e0 ^ 2 + e1 ^ 2)) * e1) 1
    have r : (e3 - e2 + 1) / (2 * (e0 ^ 2 + e1 ^ 2)) * (2 * (e0 ^ 2 + e1 ^ 2)) = e3 - e2 + 1 :=
      div_mul_cancel₀ _ (by positivity)
    set τ := (e3 - e2 + 1) / (2 * (e0 ^ 2 + e1 ^ 2))
    have i : 2 * (-τ * e0) * 1 * e0 - 2 * (τ * e1) * 1 * e1 + ((-τ * e0) ^ 2 + (τ * e1) ^ 2 - 1 ^ 2) * e2 +
        ((-τ * e0) ^ 2 + (τ * e1) ^ 2 + 1 ^ 2) * e3 =
        -(τ * (2 * (e0 ^ 2 + e1 ^ 2))) + τ ^ 2 * (e0 ^ 2 + e1 ^ 2) * (e3 + e2) + (e3 - e2) := by ring
    rw [i, r, ← z] at t
    linarith
  · have t := h (-e0) e1 (e3 + e2)
    refine le_of_mul_le_mul_left ?_ z
    nlinarith

end TargetReconstruction.Cone
