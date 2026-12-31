import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace AllDegreeColdOwnerInvoice
/-- When exterior words share an odd generator, these products vanish.
The theorem uses that fact as a ring identity, not a probabilistic claim. -/
theorem owner_merge {R : Type*} [CommRing R] (a b : R) (h : a*b=0) :
    (1+a)*(1+b)=1+(a+b) := by
  calc
    _ = 1+(a+b)+a*b := by ring
    _ = _ := by rw [h, add_zero]

theorem owner_triple {R : Type*} [CommRing R] (a b c : R)
    (hab : a*b=0) (hac : a*c=0) (hbc : b*c=0) :
    (1+a)*(1+b)*(1+c)=1+(a+b+c) := by
  rw [owner_merge a b hab, owner_merge (a+b) c (by rw [add_mul,hac,hbc,zero_add])]

theorem cold_split {R : Type*} [CommRing R] (g S Q W : R) :
    (1-g)*(S*W-Q) = (1-g)*(S-Q)+(1-g)*S*(W-1) := by ring

theorem source_capacity (a : ℝ) (ha : 0≤a) (n : ℕ) :
    1+n*a ≤ (1+a)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      have hn : 0 ≤ (n:ℝ)*a*a := by positivity
      have hi := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+a)
      push_cast
      nlinarith

theorem fresh_spend (p cap spend gain fee : ℝ) (n : ℕ)
    (h : p ≤ cap*Real.exp ((spend-gain)*n)) :
    p*Real.exp (fee*n) ≤ cap*Real.exp ((spend+fee-gain)*n) := by
  calc
    _ ≤ (cap*Real.exp ((spend-gain)*n))*Real.exp (fee*n) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc,←Real.exp_add]; congr 2; ring

#print axioms owner_merge
#print axioms owner_triple
#print axioms cold_split
#print axioms source_capacity
#print axioms fresh_spend
end AllDegreeColdOwnerInvoice
