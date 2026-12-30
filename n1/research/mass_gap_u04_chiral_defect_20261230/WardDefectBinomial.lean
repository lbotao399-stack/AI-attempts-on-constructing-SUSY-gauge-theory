import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A dimension-free extraction from a fixed binomial multiplicity
-/

namespace XuGap.WardDefect

theorem binomial (q n : ℕ) (h : q ≤ n) : n^q ≤ q^q * n.choose q := by
  induction q generalizing n with
  | zero => simp
  | succ k ih =>
    obtain _ | n := n
    · omega
    have hkn : k ≤ n := by omega
    by_cases hk : k = 0
    · simp [hk]
    have he : (n+1)*k ≤ n*(k+1) := by nlinarith
    apply le_of_mul_le_mul_right _ (pow_pos (Nat.pos_of_ne_zero hk) k)
    calc
      _ = ((n+1)*k)^k * (n+1) := by rw [mul_pow]; ring
      _ ≤ (n*(k+1))^k * (n+1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he _)
      _ = n^k * ((k+1)^k * (n+1)) := by rw [mul_pow]; ring
      _ ≤ k^k * n.choose k * ((k+1)^k * (n+1)) :=
        Nat.mul_le_mul_right _ (ih n hkn)
      _ = (k+1)^k * ((n+1) * n.choose k) * k^k := by ring
      _ = _ := by rw [Nat.succ_mul_choose_eq]; simp only [Nat.succ_eq_add_one]; ring

#print axioms XuGap.WardDefect.binomial

end XuGap.WardDefect
