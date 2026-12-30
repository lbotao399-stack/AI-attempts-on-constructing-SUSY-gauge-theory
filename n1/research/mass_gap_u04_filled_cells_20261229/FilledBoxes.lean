import XuGap.FilledBasic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting possible single-group sets at one root

A cell has one of K (1+n) offsets on each axis, including any
periodic copies, g groups, and p distinguishable places per group.
Keeping the empty bit pattern only enlarges the count.
-/

noncomputable section
namespace XuGap.Filled

abbrev BoxCode (K g p n : ℕ) :=
  (Fin 4 → Fin (K * (1+n))) × Fin g × Finset (Fin p)

def boxBudget (K g p : ℕ) : ℝ := (K:ℝ)^4 * g * 2^p

theorem boxBudget_nonneg (K g p : ℕ) : 0 ≤ boxBudget K g p := by
  unfold boxBudget
  positivity

theorem box_count {J : Type} (s : Finset J) {K g p n : ℕ}
    (e : ↥s ↪ BoxCode K g p n) : (s.card : ℝ) ≤ boxBudget K g p * (1 + (n:ℝ))^4 := by
  have h := Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_coe, BoxCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_finset] at h
  have h' : (s.card : ℝ) ≤ ((K * (1+n))^4 * (g * 2^p) : ℕ) := by exact_mod_cast h
  refine h'.trans_eq ?_
  unfold boxBudget
  push_cast
  ring

#print axioms XuGap.Filled.BoxCode
#print axioms XuGap.Filled.boxBudget
#print axioms XuGap.Filled.boxBudget_nonneg
#print axioms XuGap.Filled.box_count

end XuGap.Filled
