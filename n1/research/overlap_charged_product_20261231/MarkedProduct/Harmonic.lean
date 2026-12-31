import MarkedProduct.CommonCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The weights start with the next layer. Their harmonic sum has a one-unit endpoint correction. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

def len (j : ℕ) : ℝ := (j : ℝ) + 1

theorem len_pos (j : ℕ) : 0 < len j := by unfold len; positivity

theorem len_step (j : ℕ) : len (j+1) = len j + 1 := by simp [len]

theorem len_min (j : ℕ) : 1 ≤ len j := le_add_of_nonneg_left (Nat.cast_nonneg j)

theorem shrink (j : ℕ) :
    (len j)⁻¹ - (len (j+1))⁻¹ = 1 / (len j * len (j+1)) := by
  have a := len_pos j
  have b := len_pos (j+1)
  field_simp
  linarith [len_step j]

theorem log_step (j : ℕ) :
    (len (j+1))⁻¹ ≤ Real.log (len (j+1)) - Real.log (len j) ∧
    Real.log (len (j+1)) - Real.log (len j) ≤ (len j)⁻¹ := by
  have a := len_pos j
  have b := len_pos (j+1)
  have v := Real.log_le_sub_one_of_pos (div_pos a b)
  have w := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div a.ne' b.ne'] at v
  rw [Real.log_div b.ne' a.ne'] at w
  have x : len j / len (j+1) - 1 = -(len (j+1))⁻¹ := by
    field_simp
    linarith [len_step j]
  have y : len (j+1) / len j - 1 = (len j)⁻¹ := by
    field_simp
    linarith [len_step j]
  rw [x] at v
  exact ⟨by linarith only [v], w.trans_eq y⟩

theorem telescope (F : ℕ → ℝ) (q : ℕ) :
    ∑ j ∈ Finset.range q, (F (j+1) - F j) = F q - F 0 := by
  induction q with
  | zero => simp
  | succ q ih => rw [Finset.sum_range_succ, ih]; ring

theorem difference_sum (q : ℕ) :
    (∑ j ∈ Finset.range q, ((len j)⁻¹ - (len (j+1))⁻¹)) ≤ 1 := by
  have p := telescope (fun j => (len j)⁻¹) q
  rw [Finset.sum_sub_distrib] at p ⊢
  have a : len 0 = 1 := by simp [len]
  rw [a, inv_one] at p
  linarith only [p, (inv_pos.mpr (len_pos q))]

theorem harmonic (q : ℕ) :
    Real.log (len q) - 1 ≤ ∑ j ∈ Finset.range q, (len (j+1))⁻¹ ∧
    (∑ j ∈ Finset.range q, (len (j+1))⁻¹) ≤ Real.log (len q) := by
  have p := telescope (fun j => Real.log (len j)) q
  rw [show len 0 = 1 by simp [len], Real.log_one, sub_zero] at p
  have a := Finset.sum_le_sum (s := Finset.range q) (fun j _ => (log_step j).2)
  have b := Finset.sum_le_sum (s := Finset.range q) (fun j _ => (log_step j).1)
  have t := difference_sum q
  rw [Finset.sum_sub_distrib] at t
  exact ⟨by linarith only [a,p,t], b.trans_eq p⟩

end MarkedProduct

#print axioms MarkedProduct.len_pos
#print axioms MarkedProduct.len_step
#print axioms MarkedProduct.len_min
#print axioms MarkedProduct.shrink
#print axioms MarkedProduct.log_step
#print axioms MarkedProduct.telescope
#print axioms MarkedProduct.difference_sum
#print axioms MarkedProduct.harmonic
