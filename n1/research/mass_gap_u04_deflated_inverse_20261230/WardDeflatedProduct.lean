import XuGap.WardDeflatedIntegralCut

/-!
# Sharp dimension-free comparison by a product of q residual traces
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ)

def stack (q : ℕ) := ∏ k ∈ Finset.range q, residual x k

theorem stack_succ (k : ℕ) : stack x (k+1) = stack x k * residual x k :=
  Finset.prod_range_succ _ _

theorem product_bounds (hx : ∀ i, 0 ≤ x i) (q : ℕ) :
    totalThrough x q ≤ stack x q ∧
    stack x q ≤ totalThrough x q * (q.factorial:ℝ) := by
  induction q with
  | zero => simp [through_zero,stack]
  | succ k ih =>
    rw [stack_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have h := level_bounds x hx k
    have hn := residual_nn x hx k
    refine ⟨h.1.trans (mul_le_mul_of_nonneg_right ih.1 hn),?_⟩
    calc
      _ ≤ totalThrough x k * ↑(k.factorial) * residual x k :=
        mul_le_mul_of_nonneg_right ih.2 hn
      _ = totalThrough x k * residual x k * ↑(k.factorial) := by ring
      _ ≤ totalThrough x (k+1) * ((k:ℝ)+1) * ↑(k.factorial) :=
        mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg _)
      _ = _ := mul_assoc _ _ _

theorem stack_one (hx : ∀ i, 0 ≤ x i) (q : ℕ) : 1 ≤ stack x q :=
  (through_lower x hx q).trans (product_bounds x hx q).1

theorem final_power (hx : ∀ i, 0 ≤ x i) (q : ℕ) : residual x q ^ q ≤ stack x q := by
  have h := Finset.prod_le_prod (s := Finset.range q) (f := fun _ => residual x q)
    (g := residual x) (fun _ _ => residual_nn x hx q) (fun j hj =>
      residual_anti x (Nat.le_of_lt (Finset.mem_range.mp hj)))
  simpa [stack] using h

#print axioms XuGap.WardDeflated.stack
#print axioms XuGap.WardDeflated.stack_succ
#print axioms XuGap.WardDeflated.product_bounds
#print axioms XuGap.WardDeflated.stack_one
#print axioms XuGap.WardDeflated.final_power

end XuGap.WardDeflated
