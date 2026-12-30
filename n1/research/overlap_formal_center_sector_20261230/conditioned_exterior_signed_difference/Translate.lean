import Trace

namespace Translate

open BallTrace

def hit (u : Nat) := if u = 0 then 0 else 1

theorem bonferroni (u : Nat) : 2*u ≤ 2*hit u + u*(u-1) := by
  match u with
  | 0 => decide
  | 1 => decide
  | m+2 =>
    simp only [hit, Nat.succ_ne_zero, ↓reduceIte]
    rw [Nat.add_mul, Nat.mul_add]
    omega

theorem summed (f : Nat → Nat) (n : Nat) :
    2*sumTo f n ≤ 2*sumTo (fun i => hit (f i)) n +
                     sumTo (fun i => f i * (f i - 1)) n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    have h := bonferroni (f n)
    simp only [sumTo]
    omega

theorem thin (f : Nat → Nat) (n : Nat)
    (cost : sumTo (fun i => f i * (f i - 1)) n ≤ sumTo f n) :
    sumTo f n ≤ 2*sumTo (fun i => hit (f i)) n := by
  have h := summed f n
  omega

theorem charge (T s n A B E : Nat) (pos : 0 < n) (k : T ≤ n*s)
    (paid : n*E ≤ 2*T*(A+n*B)) :
    E ≤ 2*s*A+2*T*B := by
  have h := Nat.mul_le_mul_right A (Nat.mul_le_mul_left 2 k)
  rw [Nat.mul_add] at paid
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add, show n * (2*s*A) = 2*(n*s)*A by ac_rfl,
      show n * (2*T*B) = 2*T*(n*B) by ac_rfl]
  omega

theorem excess (f : Nat → Nat) (n C : Nat) :
    sumTo (fun i => f i - C) n + C * sumTo (fun i => if C < f i then 1 else 0) n =
      sumTo (fun i => if C < f i then f i else 0) n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    simp only [sumTo, Nat.mul_add]
    split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

end Translate
