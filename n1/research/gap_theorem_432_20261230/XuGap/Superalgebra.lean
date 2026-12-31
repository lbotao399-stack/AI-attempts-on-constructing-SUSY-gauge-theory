import Mathlib

/-!
# The two complex supercharges on the common domain, Xu §§3 and C.1

Use the ordered Pauli matrices with lower momentum components. All four
real charges are specified by the two components and their adjoints.
The common dense subspace need not be complete in the Hilbert norm.
-/

noncomputable section

open scoped InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The bispinor P, in the order identity, σ₁, σ₂, σ₃. -/
def bispinor {D : Submodule ℂ H} (P : Fin 4 → Module.End ℂ D)
    (i j : Fin 2) : Module.End ℂ D :=
  if i = j then
    if i = 0 then P 0 + P 3 else P 0 - P 3
  else
    if i = 0 then P 1 - Complex.I • P 2 else P 1 + Complex.I • P 2

/-- Xu's physical algebra. Commutation with translations is used here on
their generators restricted to the common invariant domain. -/
structure Superalgebra (D : Submodule ℂ H) where
  dense : Dense (D : Set H)
  P : Fin 4 → Module.End ℂ D
  Q : Fin 2 → Module.End ℂ D
  bar : Fin 2 → Module.End ℂ D
  adj : ∀ i (x y : D), ⟪Q i x,y⟫_ℂ = ⟪x,bar i y⟫_ℂ
  mixed : ∀ i j, Q i * bar j + bar j * Q i = (2 : ℂ) • bispinor P i j
  qq : ∀ i j, Q i * Q j + Q j * Q i = 0
  bb : ∀ i j, bar i * bar j + bar j * bar i = 0
  commQ : ∀ μ i, Commute (P μ) (Q i)
  commBar : ∀ μ i, Commute (P μ) (bar i)

variable {D : Submodule ℂ H}

theorem Superalgebra.adj_bar (S : Superalgebra D) (i : Fin 2) (x y : D) :
    ⟪S.bar i x,y⟫_ℂ = ⟪x,S.Q i y⟫_ℂ := by
  rw [← inner_conj_symm, ← S.adj, inner_conj_symm]

theorem Superalgebra.trace (S : Superalgebra D) :
    (∑ i, (S.Q i * S.bar i + S.bar i * S.Q i)) = (4 : ℂ) • S.P 0 := by
  rw [Fin.sum_univ_two, S.mixed, S.mixed, ← smul_add]
  simp only [bispinor, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
  rw [show S.P 0 + S.P 3 + (S.P 0 - S.P 3) = S.P 0 + S.P 0 by abel,
    ← two_smul ℂ, smul_smul]
  norm_num

theorem Superalgebra.diagonal (S : Superalgebra D) (i : Fin 2) (ψ : D) :
    (⟪ψ,(S.Q i * S.bar i + S.bar i * S.Q i) ψ⟫_ℂ).re =
        ‖S.Q i ψ‖^2 + ‖S.bar i ψ‖^2 := by
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, inner_add_right,
      ← S.adj_bar i ψ (S.bar i ψ), ← S.adj i ψ (S.Q i ψ), Complex.add_re, add_comm]
  exact congrArg₂ (· + ·) (inner_self_eq_norm_sq (𝕜 := ℂ) _) (inner_self_eq_norm_sq (𝕜 := ℂ) _)

theorem Superalgebra.charge_cost (S : Superalgebra D) (ψ : D) :
    (∑ i, (‖S.Q i ψ‖^2 + ‖S.bar i ψ‖^2)) = 4 * (⟪ψ,S.P 0 ψ⟫_ℂ).re := by
  rw [Fin.sum_univ_two, ← S.diagonal, ← S.diagonal, ← Complex.add_re, ← inner_add_right,
    ← LinearMap.add_apply, ← Fin.sum_univ_two (fun i => S.Q i * S.bar i + S.bar i * S.Q i),
    S.trace, LinearMap.smul_apply, inner_smul_right]
  simp

theorem Superalgebra.positive (S : Superalgebra D) (ψ : D) :
    0 ≤ (⟪ψ,S.P 0 ψ⟫_ℂ).re := by
  have h := S.charge_cost ψ
  have hp : 0 ≤ ∑ i, (‖S.Q i ψ‖^2 + ‖S.bar i ψ‖^2) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  linarith

theorem Superalgebra.component (S : Superalgebra D) (ψ : D) (i : Fin 2) :
    ‖S.Q i ψ‖^2 + ‖S.bar i ψ‖^2 ≤ 4 * (⟪ψ,S.P 0 ψ⟫_ℂ).re := by
  rw [← S.charge_cost]
  exact Finset.single_le_sum (f := fun j => ‖S.Q j ψ‖^2 + ‖S.bar j ψ‖^2)
    (fun _ _ => by positivity) (Finset.mem_univ i)

theorem Superalgebra.vacuum (S : Superalgebra D) (Ω : D) (hΩ : S.P 0 Ω = 0) (i : Fin 2) :
    S.Q i Ω = 0 ∧ S.bar i Ω = 0 := by
  have h := S.component Ω i
  rw [hΩ, inner_zero_right, Complex.zero_re, mul_zero] at h
  constructor <;> apply norm_eq_zero.mp <;>
    nlinarith [sq_nonneg ‖S.Q i Ω‖, sq_nonneg ‖S.bar i Ω‖]

theorem Superalgebra.charge_bound (S : Superalgebra D) (ψ : D) (i : Fin 2)
    {E : ℝ} (he : 0 ≤ E) (hψ : ‖S.P 0 ψ‖ ≤ E * ‖ψ‖) :
    ‖S.Q i ψ‖ ≤ 2 * Real.sqrt E * ‖ψ‖ ∧ ‖S.bar i ψ‖ ≤ 2 * Real.sqrt E * ‖ψ‖ := by
  have h := S.component ψ i
  have h1 := (Complex.re_le_norm ⟪ψ,S.P 0 ψ⟫_ℂ).trans (norm_inner_le_norm ψ (S.P 0 ψ))
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hψ (norm_nonneg _))
  have h3 : (2 * Real.sqrt E * ‖ψ‖)^2 = 4 * (‖ψ‖ * (E * ‖ψ‖)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt he]
    ring
  have hp : 0 ≤ 2 * Real.sqrt E * ‖ψ‖ := by positivity
  constructor <;> nlinarith [sq_nonneg ‖S.Q i ψ‖, sq_nonneg ‖S.bar i ψ‖]

end XuGap
