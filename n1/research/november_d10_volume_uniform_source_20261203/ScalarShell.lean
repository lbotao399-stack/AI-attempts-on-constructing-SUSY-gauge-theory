import Std

/-! Dyadic summation and total-diagonal Taylor balance in the all-degree scalar cycle estimate.
The Fourier bounds and the weak-coupling theorem are separate analytic inputs. -/

namespace D10.ScalarShell

/-- Finite sum 1+q+...+q^n. -/
def shellSum (q : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => 1 + q * shellSum q n

theorem summable_shells (q n : Nat) (hq : 2 ≤ q) :
    shellSum q n + 1 ≤ 2 * q^n := by
  induction n with
  | zero => simp [shellSum]
  | succ n ih =>
    calc
      shellSum q (n+1) + 1 = 2 + q * shellSum q n := by simp [shellSum]; omega
      _ ≤ q + q * shellSum q n := by omega
      _ = q * (shellSum q n + 1) := by simp [Nat.mul_add, Nat.add_comm]
      _ ≤ q * (2 * q^n) := Nat.mul_le_mul_left q ih
      _ = 2 * q^(n+1) := by simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_assoc]

/-- At the three superficially divergent orders, after multiplying by
the Taylor gain the shell price is R/N. The denominator is cleared. -/
theorem jet_shell_balance (r R N : Nat) (lo : 2 ≤ r) (hi : r ≤ 4) :
    N^(4-r) * R^(r-1) * R^(5-r) * N = N^(5-r) * R^3 * R := by
  have hr : r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr with h | h | h <;> subst r <;> simp <;> grind only

/-- The same shell series controls the unsubtracted integrable orders r ≥ 5. -/
theorem high_order_shells (r n : Nat) (hr : 5 ≤ r) :
    shellSum (2^(r-4)) n + 1 ≤ 2 * (2^(r-4))^n := by
  apply summable_shells
  have pos : 1 ≤ r - 4 := by omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) pos
  simpa using h

#print axioms high_order_shells
#print axioms summable_shells
#print axioms jet_shell_balance

end D10.ScalarShell
