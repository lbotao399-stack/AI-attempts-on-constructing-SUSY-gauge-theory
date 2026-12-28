import XuGap.TopOrientation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Multilinearity of the native ordered word at every source degree
-/

open Function
variable {N k r : ℕ} [NeZero N]

theorem row_product (f : Rows N k) (j : Fin k) (x : Row N) (i : Fin N → Fin N) :
    singles (update f j x) i =
      x (i (posAt N j.val)) * ∏ a ∈ univ \ {j}, f a (i (posAt N a.val)) := by
  rw [singles,prod_eq_mul_prod_diff_singleton (mem_univ j),update_self]
  congr 1
  apply prod_congr rfl
  intro t ht
  rw [update_of_ne (show t ≠ j from (mem_sdiff.mp ht).2 ∘ mem_singleton.mpr)]

variable (A : Kernel N) (f : Rows N k) (j : Fin k) (x y : Row N)

theorem row_add :
    orderedWord N k A (update f j (x+y)) =
      orderedWord N k A (update f j x) + orderedWord N k A (update f j y) := by
  by_cases hs : k ≤ N ∧ (N-k)%2 = 0
  · have h : k + 2*((N-k)/2) = N := by omega
    rw [ordered_balance _ _ h,ordered_balance _ _ h,ordered_balance _ _ h,← add_div]
    congr 1
    unfold alternate
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro π _
    simp only [integrand,row_product,Pi.add_apply,add_mul,mul_add]
  simp [word_empty_degree A _ hs]

theorem row_smul (c : ℂ) :
    orderedWord N k A (update f j (c • x)) = c • orderedWord N k A (update f j x) := by
  by_cases hs : k ≤ N ∧ (N-k)%2 = 0
  · have h : k + 2*((N-k)/2) = N := by omega
    rw [ordered_balance _ _ h,ordered_balance _ _ h,smul_eq_mul,← mul_div_assoc]
    congr 1
    unfold alternate
    rw [mul_sum]
    apply sum_congr rfl
    intro π _
    simp only [integrand,row_product,Pi.smul_apply,smul_eq_mul]
    ring
  simp [word_empty_degree A _ hs]

def linearWord {N : ℕ} [NeZero N] (A : Kernel N) (k : ℕ) : MultilinearMap ℂ (fun _ : Fin k => Row N) ℂ where
  toFun := orderedWord N k A
  map_update_add' := by
    intro inst f i x y
    have t : inst = instDecidableEqFin k := Subsingleton.elim _ _
    subst inst
    exact row_add A f i x y
  map_update_smul' := by
    intro inst f i c x
    have t : inst = instDecidableEqFin k := Subsingleton.elim _ _
    subst inst
    exact row_smul A f i x c

theorem linearWord_apply : linearWord A k f = orderedWord N k A f := rfl

#print axioms XuGap.OriginalMeasure.row_product
#print axioms XuGap.OriginalMeasure.row_add
#print axioms XuGap.OriginalMeasure.row_smul
#print axioms XuGap.OriginalMeasure.linearWord_apply

end XuGap.OriginalMeasure
