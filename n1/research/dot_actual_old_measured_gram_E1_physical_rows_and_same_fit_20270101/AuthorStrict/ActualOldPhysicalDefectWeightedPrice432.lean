import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A local output-row currency for the actual two-strike defect. It uses
symmetry, not a uniform global weak-field assumption. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
open Matrix
variable {C:Type*} [Fintype C]

theorem actualOldPhysicalDefectWeightedPrice432 (D:Matrix C C ℝ) (hSym:Dᵀ=D) (E:C→ℝ):
    |E⬝ᵥ(D*ᵥE)| ≤ ∑ i:C, E i ^ 2 * ∑ j:C, |D i j| := by
  classical
  have hs (i j:C) : D i j = D j i := by
    have h := congrFun (congrFun hSym j) i
    exact h
  have hp (i j:C) : |E i * (D i j * E j)| ≤ |D i j| * (E i ^ 2+E j ^ 2)/2 := by
    rw [abs_mul,abs_mul]
    have h : |E i| * |E j| ≤ (E i^2+E j^2)/2 := by
      nlinarith [sq_nonneg (|E i|-|E j|), sq_abs (E i), sq_abs (E j)]
    calc
      |E i| *(|D i j| *|E j|) = |D i j| *(|E i| *|E j|) := by ring
      _ ≤ |D i j| *((E i^2+E j^2)/2) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = _ := by ring
  have he : (∑ i:C, ∑ j:C, |D i j| *(E i^2+E j^2)/2) = ∑ i:C,E i^2*(∑ j:C, |D i j|) := by
    have ha : (∑ i:C, ∑ j:C, |D i j| * E i^2) = ∑ i:C,E i^2*(∑ j:C, |D i j|) := by
      apply Finset.sum_congr rfl; intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj; ring
    have hb : (∑ i:C, ∑ j:C, |D i j| *E j^2) = ∑ i:C, ∑ j:C, |D i j| *E i^2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro j hj
      rw [hs j i]
    calc
      (∑ i:C, ∑ j:C, |D i j| * (E i^2+E j^2)/2) =
          ((∑ i:C, ∑ j:C, |D i j| * E i^2) +
           (∑ i:C, ∑ j:C, |D i j| * E j^2))/2 := by
        simp_rw [mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
      _ = _ := by rw [hb, ha]; ring
  change |∑ i:C, E i * (∑ j:C, D i j * E j)| ≤ _
  simp only [Finset.mul_sum]
  calc
    |∑ i:C,∑ j:C,E i*(D i j*E j)| ≤ ∑ i:C, |∑ j:C,E i*(D i j*E j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i:C,∑ j:C, |E i*(D i j*E j)| := Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i:C,∑ j:C, |D i j| *(E i^2+E j^2)/2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hp i j
    _ = _ := by simpa only [Finset.mul_sum] using he
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPhysicalDefectWeightedPrice432
