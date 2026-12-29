import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CellPairs
set_option maxHeartbeats 1000000

/-!
The exterior of a union controls the part orthogonal to one line.
A rejected coordinate moves to a fresh group at each recurrence
step. The number of slots places a fixed bound on the recursion.
-/

variable {α : Type*}

theorem outside_fraction (s : Finset α) (localSq : α → ℝ)
    {Γ outsideSq totalSq : ℝ}
    (covered : totalSq ≤ outsideSq + ∑ i ∈ s, localSq i)
    (estimate : ∀ i ∈ s, localSq i ≤ Γ ^ 2 * outsideSq) :
    totalSq ≤ (1 + s.card * Γ ^ 2) * outsideSq := by
  have h := Finset.sum_le_sum estimate
  rw [Finset.sum_const, nsmul_eq_mul] at h
  linarith

theorem group_bound (s : Finset α) (loss : α → ℝ)
    {group H Γ J next : ℝ}
    (budget : group ^ 2 ≤ H ^ 2 + ∑ i ∈ s, loss i)
    (shift : ∀ i ∈ s, loss i ≤ Γ ^ 2 * (J * next ^ 2)) :
    group ^ 2 ≤ H ^ 2 + s.card * Γ ^ 2 * J * next ^ 2 := by
  have h := Finset.sum_le_sum shift
  rw [Finset.sum_const, nsmul_eq_mul] at h
  linarith

theorem separated_induction (w : ℕ → ℝ) (n : ℕ) {p H : ℝ}
    (hp : 0 ≤ p) (endBound : w 0 ^ 2 ≤ H ^ 2)
    (move : ∀ i < n, w (i+1) ^ 2 ≤ H ^ 2 + p * w i ^ 2) :
    w n ^ 2 ≤ (1+p) ^ n * H ^ 2 := by
  induction n with
  | zero => simpa using endBound
  | succ n ih =>
    have prev := ih fun i hi ↦ move i (by omega)
    have b := mul_le_mul_of_nonneg_left prev hp
    have more := mul_le_mul_of_nonneg_right
      (one_le_pow₀ (show (1:ℝ) ≤ 1+p by linarith) (n := n)) (sq_nonneg H)
    rw [pow_succ (1+p) n]
    linarith [move n (by omega)]

theorem many_assignments (s : Finset α) (piece : α → ℝ)
    {B J : ℝ} {m : ℕ} (card : (s.card : ℝ) ≤ J ^ m)
    (uniform : ∀ i ∈ s, piece i ^ 2 ≤ B ^ 2) :
    ∑ i ∈ s, piece i ^ 2 ≤ J ^ m * B ^ 2 := by
  have h := Finset.sum_le_sum uniform
  rw [Finset.sum_const, nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right card (sq_nonneg B))

theorem rank_width {q b t ν : ℝ}
    (hq : 0 ≤ q) (hb : 0 < b) (ht : 0 < t)
    (wide : 128 * t ≤ ν ^ 4 * b) :
    64 * (q / b) ≤ ν ^ 4 * (q / t / 2) := by
  have h := mul_le_mul_of_nonneg_left wide hq
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), div_mul_eq_mul_div]
  rw [div_le_div_iff₀ hb ht]
  linarith

#print axioms Overlap.CellPairs.outside_fraction
#print axioms Overlap.CellPairs.group_bound
#print axioms Overlap.CellPairs.separated_induction
#print axioms Overlap.CellPairs.many_assignments
#print axioms Overlap.CellPairs.rank_width

end Overlap.CellPairs
