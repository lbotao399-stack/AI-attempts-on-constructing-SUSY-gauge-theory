import OriginalActualLocalGaugeComparison851
import Mathlib.Tactic

noncomputable section
namespace XuGap.ActualLocalGaugeComparison851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01
open scoped BigOperators

/-- The literal local comparison roster is chosen independently at every
numbered physical site of a component, before signs and word reductions. -/
theorem localRegion_absCoefficientBound {n : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (x : J → Site n) (r : J → SU2) :
    (∑ k : J → Key, ∏ j : J, ‖(localTerm (x j) (r j) (k j)).1‖) ≤
      ((8^12 : ℝ) * (Nat.factorial 12 : ℝ)) ^ Fintype.card J := by
  classical
  calc
    _ ≤ ∑ _k : J → Key, ∏ _j : J, (Nat.factorial 12 : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.prod_le_prod (fun j _ => norm_nonneg _)
      intro j hj
      exact localTerm_coeff (x j) (r j) (k j)
    _ = (Fintype.card Key : ℝ)^Fintype.card J *
          (Nat.factorial 12 : ℝ)^Fintype.card J := by
      simp only [Finset.prod_const, Finset.card_univ, Finset.sum_const, nsmul_eq_mul, Fintype.card_fun, Nat.cast_pow]
    _ ≤ (8^12:ℝ)^Fintype.card J * (Nat.factorial 12 : ℝ)^Fintype.card J := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast key_card) _
    _ = _ := by rw [mul_pow]

theorem localRegion_wordLength {n : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (x : J → Site n) (r : J → SU2) (k : J → Key) :
    (∑ j : J, (localTerm (x j) (r j) (k j)).2.length) ≤ 48 * Fintype.card J := by
  classical
  calc
    _ ≤ ∑ _j : J, (48:ℕ) :=
      Finset.sum_le_sum (fun j _ => localTerm_length (x j) (r j) (k j))
    _ = _ := by simp [Nat.mul_comm]
end XuGap.ActualLocalGaugeComparison851

#print axioms XuGap.ActualLocalGaugeComparison851.localRegion_absCoefficientBound
#print axioms XuGap.ActualLocalGaugeComparison851.localRegion_wordLength
