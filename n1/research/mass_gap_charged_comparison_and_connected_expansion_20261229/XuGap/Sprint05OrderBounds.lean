import XuGap.Sprint05CycleFloor
import Mathlib.Data.Nat.Choose.Bounds

/-!
Exact integer counts before the common exponential divisor.
Here n+1 is the number of occurrences and 2n the extracted edge count.
-/
open Finset
namespace XuGap.Sprint05

theorem two_tree_count (n : ℕ) :
    2 ^ n * Nat.factorial (2*n) ≤ 8 ^ n * (Nat.factorial n * Nat.factorial n) := by
  have hc : (n+n).choose n ≤ 2 ^ (n+n) := by
    by_cases h : n = 0
    · simp [h]
    · exact (Nat.choose_le_two_pow (n+n) n (by omega)).le
  rw [two_mul, ← Nat.add_choose_mul_factorial_mul_factorial]
  calc
    _ ≤ 2 ^ n * (2 ^ (n+n) * Nat.factorial n * Nat.factorial n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
    _ = _ := by rw [pow_add, show 8 = 2 * (2 * 2) by rfl, mul_pow, mul_pow]; ac_rfl

theorem order_envelope (m n : ℕ) (hm : 0 < m) :
    m.choose (2*n) ^ 2 * (2 ^ n * Nat.factorial (2*n)) ≤
      2 ^ (2*m) * (8 ^ n * (Nat.factorial n * Nat.factorial n)) := by
  apply Nat.mul_le_mul _ (two_tree_count n)
  rw [two_mul m, pow_add, sq]
  exact Nat.mul_le_mul (Nat.choose_le_two_pow _ _ hm).le (Nat.choose_le_two_pow _ _ hm).le

theorem factorial_barrier (C N : ℕ) (hc : 0 < C) :
    ∃ n ≥ N, C ^ (n+1) * Nat.factorial (n+1) < (univ.image (@ends n)).card := by
  let m := (2 * C^2)^2 + N + 1
  let n := m + m
  have hm : 0 < m := Nat.succ_pos _
  have hn : 0 < n := Nat.add_pos_left hm _
  refine ⟨n, by unfold n m; omega, ?_⟩
  have hb : C ^ (n+1) * (n+1) < Nat.factorial n := by
    calc
      _ ≤ C ^ (2*n) * 2 ^ n :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hc (by omega)) (Nat.lt_two_pow_self)
      _ = ((2 * C^2)^2)^m := by
        rw [pow_mul C 2 n, mul_comm, ← mul_pow, ← pow_mul, two_mul m]
      _ < (m+1)^m := Nat.pow_lt_pow_left (by unfold m; omega) hm.ne'
      _ ≤ Nat.factorial m * (m+1)^m :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ Nat.factorial n := Nat.factorial_mul_pow_le_factorial
  rw [quartic_floor, Nat.factorial_succ, ← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right hb (Nat.factorial_pos n)

/-- Even injective label assignments retain the factorial lower bound
up to an exponential factor. One site is fixed by the external row. -/
theorem distinct_sites (n : ℕ) :
    (n+1)^n * (univ.image (@ends n)).card ≤
      4^n * Fintype.card (Orders n × Equiv.Perm (Fin n)) := by
  have h0 : Nat.factorial n * (n+1)^n ≤ Nat.factorial (2*n) := by
    rw [two_mul]
    exact Nat.factorial_mul_pow_le_factorial
  have h1 := two_tree_count n
  rw [show 8 = 2 * 4 by rfl, mul_pow, mul_assoc] at h1
  have h2 := h0.trans (Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos n))
  rw [quartic_floor]
  simp only [Orders, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  calc
    _ = Nat.factorial n * (n+1)^n * Nat.factorial n := by ac_rfl
    _ ≤ _ := by rw [← mul_assoc (4^n)]; exact Nat.mul_le_mul_right _ h2

end XuGap.Sprint05

#print axioms XuGap.Sprint05.two_tree_count
#print axioms XuGap.Sprint05.order_envelope
#print axioms XuGap.Sprint05.factorial_barrier
#print axioms XuGap.Sprint05.distinct_sites
