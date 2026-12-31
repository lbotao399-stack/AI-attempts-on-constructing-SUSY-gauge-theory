import OddVacuum.Evaluate

/-! Multiplying by X moves even powers into the odd argument. Its real evaluation contributes one positive mass, which cancels on the same field. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexOrder
open Polynomial SeaDisk
namespace OddVacuum

variable {P : ℂ[X]} {r : ℕ}

theorem bright_X (h : Bright P) : Bright (X*P) := by
  intro i
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul]; exact h i

theorem even_price (s : Stride (entries P)) (p : Bright P)
    (z : ∀ i, entries P (2*i+1) = 0)
    (u : 0 < entries P (2*r))
    (h : entries P (2*r) ≤ 2 * entries P (2*r+2)) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ (P.eval (m:ℂ)).re ≤
      2^(r+1) * entries P (2*r) * m^(2*r) := by
  have w : ∀ i, entries (X*P) (2*i) = 0 := by
    intro i
    rw [entries_X]
    cases i with
    | zero => rfl
    | succ i => rw [Nat.mul_succ]; exact z i
  have q : ∀ i, entries (X*P) (i+1) = entries P i := by
    intro i
    rw [entries_X]; rfl
  obtain ⟨m,b,v,t⟩ := local_price (r:=r) (step_X p s) (bright_X p) w
    (by rwa [q]) (by rwa [q,show 2*r+1+2 = 2*r+2+1 by omega,q])
  refine ⟨m,b,v,le_of_mul_le_mul_right ?_ b⟩
  rw [q,eval_mul,eval_X,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,pow_succ m,← mul_assoc] at t
  rw [mul_comm _ m]
  exact t

end OddVacuum

#print axioms OddVacuum.bright_X
#print axioms OddVacuum.even_price
