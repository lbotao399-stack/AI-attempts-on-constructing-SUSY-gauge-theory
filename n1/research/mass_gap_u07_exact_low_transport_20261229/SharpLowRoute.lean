import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Counting every traversal with its true multiplicity

The vector increments have already been parallel transported to one
frame. The inequality is unchanged when an edge is traversed backwards.
-/

noncomputable section
namespace XuGap.SharpLow

variable {E J : Type*} [NormedAddCommGroup E] [Fintype J]
    [DecidableEq J] {k : ℕ} (edge : Fin k → J)

def visits (j : J) : ℝ := ∑ i, if edge i = j then (1:ℝ) else 0

theorem count_path (d : J → ℝ) : ∑ j, visits edge j * d j = ∑ i, d (edge i) := by
  simp only [visits,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem step_square (u : Fin k → E) :
    ‖∑ i, u i‖^2 ≤ (k : ℝ) * ∑ i, ‖u i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
    (f := fun _ : Fin k => (1:ℝ)) (g := fun i => ‖u i‖^2) (r := fun i => ‖u i‖)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (by simp)
  simpa using h

theorem direct_cost (d : J → ℝ) (u : Fin k → E)
    (hu : ∀ i, ‖u i‖^2 ≤ d (edge i)) (v z : E)
    (η L : ℝ) (hη : ‖(v - z) - ∑ i, u i‖^2 ≤ η) (hL : (k : ℝ) ≤ L) :
    ‖v - z‖^2 ≤ 2 * L * (∑ j, visits edge j * d j) + 2 * η := by
  have h1 := (step_square u).trans
    (mul_le_mul hL (Finset.sum_le_sum fun i _ => hu i)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) ((Nat.cast_nonneg k).trans hL))
  have h2 := norm_add_le ((v - z) - ∑ i, u i) (∑ i, u i)
  rw [sub_add_cancel] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [count_path]
  nlinarith only [h1,hη,h3,sq_nonneg (‖∑ i, u i‖ - ‖v - z - ∑ i, u i‖)]

#print axioms XuGap.SharpLow.visits
#print axioms XuGap.SharpLow.count_path
#print axioms XuGap.SharpLow.step_square
#print axioms XuGap.SharpLow.direct_cost

end XuGap.SharpLow
