import Mathlib.Data.Matrix.Rank
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise envelope from the actual complex determinant, with a
degree-only loss. No control of moments of repeated inverse rows is used. -/

namespace VacuumRank

open Matrix
variable {k : ℕ}

theorem unit_smul_norm (e : ℤˣ) (z : ℂ) : ‖e • z‖ = ‖z‖ := by
  rcases Int.units_eq_one_or e with h | h <;> simp [h, Units.smul_def]

theorem leibniz {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {D : ℝ} (h : ∀ i j, ‖A i j‖ ≤ D) :
    ‖A.det‖ ≤ (n.factorial : ℝ) * D ^ n := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), D ^ n := by
      apply Finset.sum_le_sum
      intro σ _
      rw [unit_smul_norm, norm_prod]
      have hm : (∏ i, ‖A (σ i) i‖) ≤ ∏ _ : Fin n, D :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => h _ _
      simpa using hm
    _ = _ := by simp [Fintype.card_perm]

noncomputable def price (k : ℕ) (D : ℝ) : ℝ :=
  Real.sqrt ((2*k).factorial : ℝ) * D ^ k

theorem price_pos (k : ℕ) {D : ℝ} (hD : 0 < D) : 0 < price k D := by
  have : 0 < (2*k).factorial := Nat.factorial_pos _
  unfold price
  positivity

theorem pf_bound (A : Matrix (Fin (2*k)) (Fin (2*k)) ℂ) (w : ℂ)
    (hid : w ^ 2 = A.det) {D : ℝ} (hD : 0 ≤ D) (h : ∀ i j, ‖A i j‖ ≤ D) :
    ‖w‖ ≤ price k D := by
  have hsq : ‖w‖ ^ 2 ≤ (price k D) ^ 2 := by
    rw [← norm_pow, hid, price, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul,
      Nat.mul_comm k]
    exact leibniz A h
  have : 0 ≤ price k D := by unfold price; positivity
  nlinarith [norm_nonneg w]

end VacuumRank

#print axioms VacuumRank.unit_smul_norm
#print axioms VacuumRank.leibniz
#print axioms VacuumRank.price
#print axioms VacuumRank.price_pos
#print axioms VacuumRank.pf_bound
