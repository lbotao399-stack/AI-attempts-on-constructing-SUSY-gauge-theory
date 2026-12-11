import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace D06WardSplit142
def adEntry (d e x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => d * adEntry d e x n - adEntry d e x n * e

theorem adEntry_closed (d e x : ℝ) (n : ℕ) :
    adEntry d e x n = (d-e)^n*x := by
  induction n with
  | zero => simp [adEntry]
  | succ n ih => rw [adEntry, ih, pow_succ]; ring

theorem reverse_entry (d e x : ℝ) (n : ℕ) :
    adEntry e d x n = (-1:ℝ)^n * adEntry d e x n := by
  simp only [adEntry_closed]
  have h : e-d=(-1:ℝ)*(d-e) := by ring
  rw [h, mul_pow]; ring

theorem even_part (d e x : ℝ) (n : ℕ) :
    (adEntry d e x (2*n) + adEntry e d x (2*n))/2 = adEntry d e x (2*n) := by
  rw [reverse_entry, pow_mul]
  norm_num

theorem odd_part (d e x : ℝ) (n : ℕ) :
    adEntry d e x (2*n+1) + adEntry e d x (2*n+1) = 0 := by
  rw [reverse_entry, pow_succ, pow_mul]; norm_num

theorem split_price (a b r g η : ℝ) :
    (η*r)^2*a+(η*g)^2*b=η^2*(r^2*a+g^2*b) := by ring

#print axioms adEntry_closed
#print axioms reverse_entry
#print axioms even_part
#print axioms odd_part
#print axioms split_price
end D06WardSplit142
