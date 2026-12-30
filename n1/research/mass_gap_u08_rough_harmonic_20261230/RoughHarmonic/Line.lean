import RoughHarmonic.Loomis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# A cyclic line bound with counting measure

We cut the cycle at zero only to prove the telescoping identity. The
final variation is cyclic. The values can be the norms of twisted
spinors since link transport and the sign at the seam are isometries.
-/
namespace RoughHarmonic
noncomputable section
variable {n : ℕ}

abbrev Axis (n : ℕ) := Fin (n+1)

/-- The successor property off the cut. Bijectivity then fixes the last edge. -/
def Forward (σ : Equiv.Perm (Axis n)) : Prop :=
  ∀ j : Fin n, σ j.castSucc = j.succ

theorem prefix_diff (σ : Equiv.Perm (Axis n)) (hσ : Forward σ)
    (u : Axis n → ℝ) (i : Axis n) :
    u i - u 0 = ∑ j, if j < i then u (σ j) - u j else 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have cut (j : Axis n) :
        (if j < i.succ then u (σ j) - u j else 0) =
        (if j < i.castSucc then u (σ j) - u j else 0) +
        (if j = i.castSucc then u (σ j) - u j else 0) := by
      simp only [← Fin.le_castSucc_iff]
      rcases lt_trichotomy j i.castSucc with hj | hj | hj
      · simp [hj, hj.le, hj.ne]
      · simp [hj]
      · simp [not_le_of_gt hj, not_lt_of_ge hj.le, hj.ne']
    simp_rw [cut]
    rw [Finset.sum_add_distrib, ← ih, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), hσ i]
    ring

theorem cycle_diameter (σ : Equiv.Perm (Axis n)) (hσ : Forward σ)
    (u : Axis n → ℝ) (i k : Axis n) :
    u i - u k ≤ ∑ j, |u (σ j) - u j| := by
  rw [show u i - u k = (u i - u 0) - (u k - u 0) by ring,
    prefix_diff σ hσ u i, prefix_diff σ hσ u k, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · simp
  · exact (sub_zero _).le.trans (le_abs_self _)
  · rw [zero_sub]
    exact neg_le_abs _
  · simp

def lineBudget (σ : Equiv.Perm (Axis n)) (v : Axis n → ℝ) : ℝ :=
  (∑ j, v j ^ 3) / (n+1 : ℝ) + ∑ j, |v (σ j) ^ 3 - v j ^ 3|

theorem line_bound (σ : Equiv.Perm (Axis n)) (hσ : Forward σ)
    (v : Axis n → ℝ) (i : Axis n) : v i ^ 3 ≤ lineBudget σ v := by
  let V := ∑ j, |v (σ j) ^ 3 - v j ^ 3|
  have h : ∀ k, v i ^ 3 - V ≤ v k ^ 3 := fun k =>
    sub_le_comm.mp (cycle_diameter σ hσ (fun j => v j ^ 3) i k)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun k _ => h k)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_comm] at hs
  change v i ^ 3 ≤ (∑ j, v j ^ 3) / (n+1 : ℝ) + V
  exact sub_le_iff_le_add.mp ((le_div_iff₀ (by positivity : (0:ℝ) < n+1)).mpr hs)

theorem cube_variation (x y : ℝ) :
    |x^3 - y^3| ≤ 3/2 * (x^2 + y^2) * |x-y| := by
  have hp : 0 ≤ x^2 + x*y + y^2 := by nlinarith [sq_nonneg (x+y)]
  rw [show x^3 - y^3 = (x^2+x*y+y^2) * (x-y) by ring, abs_mul,
    abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (x-y)]) (abs_nonneg _)

end
end RoughHarmonic

#print axioms RoughHarmonic.prefix_diff
#print axioms RoughHarmonic.cycle_diameter
#print axioms RoughHarmonic.line_bound
#print axioms RoughHarmonic.cube_variation
