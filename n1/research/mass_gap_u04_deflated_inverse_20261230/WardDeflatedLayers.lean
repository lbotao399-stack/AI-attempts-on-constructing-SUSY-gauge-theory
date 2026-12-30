import XuGap.WardDefectRetain

/-!
# The first degrees of a finite product, with the constant term
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ)

def item (u : Finset I) := ∏ i ∈ u, x i

def totalThrough (q : ℕ) := ∑ u : Finset I, if u.card ≤ q then item x u else 0

omit [Fintype I] [DecidableEq I] in
theorem item_nn (hx : ∀ i, 0 ≤ x i) (u : Finset I) : 0 ≤ item x u :=
  Finset.prod_nonneg fun i _ => hx i

omit [DecidableEq I] in
theorem through_lower (hx : ∀ i, 0 ≤ x i) (q : ℕ) : 1 ≤ totalThrough x q := by
  have h := Finset.single_le_sum
    (f := fun u : Finset I => if u.card ≤ q then item x u else 0)
    (fun i _ => by dsimp only; split; exact item_nn x hx i; exact le_rfl)
    (Finset.mem_univ ∅)
  simpa only [totalThrough,Finset.card_empty,Nat.zero_le,if_true,item,Finset.prod_empty] using h

omit [DecidableEq I] in
theorem through_nn (hx : ∀ i, 0 ≤ x i) (q : ℕ) : 0 ≤ totalThrough x q :=
  zero_le_one.trans (through_lower x hx q)

omit [DecidableEq I] in
theorem through_zero : totalThrough x 0 = 1 := by
  classical
  simp [totalThrough,item,Nat.le_zero,Finset.card_eq_zero]

#print axioms XuGap.WardDeflated.item
#print axioms XuGap.WardDeflated.totalThrough
#print axioms XuGap.WardDeflated.item_nn
#print axioms XuGap.WardDeflated.through_lower
#print axioms XuGap.WardDeflated.through_nn
#print axioms XuGap.WardDeflated.through_zero

end XuGap.WardDeflated
