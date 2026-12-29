import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Age starts at the microscopic end. All arrays are allowed to change type
with age. A is the full child sum. The recursion is for the coefficient
of the two distinct marks, with the same column, projection and inverse.
-/

noncomputable section
namespace XuGap.Sprint02

structure Transport (X : ℕ → Type) (C : Type) [∀ n, NormedAddCommGroup (X n)]
    [NormedAddCommGroup C] where
  A : ∀ n, X n →+ X (n+1)
  U : ∀ n, C →+ X n
  P : ∀ n, X n →+ C
  R : ℕ → C →+ C
  inv : ℕ → C →+ C
  sectionP : ∀ n c, P n (U n c) = c
  transfer : ∀ n c, A n (U n c) = U (n+1) (R n c)
  leftInv : ∀ n c, inv n (R n c) = c

namespace Transport
variable {X : ℕ → Type} {C : Type} [∀ n, NormedAddCommGroup (X n)] [NormedAddCommGroup C]
variable (T : Transport X C) (J : ∀ n, X (n+1))

def Q (n : ℕ) : X n →+ X n := AddMonoidHom.id _ - (T.U n).comp (T.P n)

def mixed : ∀ n, X n
  | 0 => 0
  | n + 1 => T.A n (mixed n) + J n

def remn (n : ℕ) := T.Q n (T.mixed J n)

def drive (n : ℕ) := T.A n (T.remn J n) + J n

def inc (n : ℕ) := T.P (n+1) (T.drive J n)

def back : ℕ → C →+ C
  | 0 => AddMonoidHom.id _
  | n + 1 => (back n).comp (T.inv n)

def bare (n : ℕ) := T.back n (T.P n (T.mixed J n))

theorem PQ (n : ℕ) (v : X n) : T.P n (T.Q n v) = 0 := by
  change T.P n (v - T.U n (T.P n v)) = 0
  rw [map_sub, T.sectionP, sub_self]

theorem split_step (n : ℕ) :
    T.mixed J (n+1) = T.U (n+1) (T.R n (T.P n (T.mixed J n))) + T.drive J n := by
  rw [← T.transfer, drive]
  change T.A n (T.mixed J n) + J n =
    _ + (T.A n (T.mixed J n - T.U n (T.P n (T.mixed J n))) + J n)
  rw [map_sub]
  abel

theorem read_step (n : ℕ) :
    T.P (n+1) (T.mixed J (n+1)) = T.R n (T.P n (T.mixed J n)) + T.inc J n := by
  rw [T.split_step J n, map_add, T.sectionP]
  rfl

theorem remn_step (n : ℕ) : T.remn J (n+1) = T.Q (n+1) (T.drive J n) := by
  change T.mixed J (n+1) - T.U (n+1) (T.P (n+1) (T.mixed J (n+1))) = _
  rw [T.read_step J n, T.split_step J n, map_add]
  exact add_sub_add_left_eq_sub _ _ _

theorem bare_step (n : ℕ) :
    T.bare J (n+1) = T.bare J n + T.back (n+1) (T.inc J n) := by
  unfold bare
  rw [T.read_step J n, map_add]
  change T.back n (T.inv n (T.R n _)) + _ = _
  rw [T.leftInv]

theorem bare_sum (n : ℕ) : T.bare J n =
    ∑ j ∈ Finset.range n, T.back (j+1) (T.inc J j) := by
  induction n with
  | zero => simp [bare, mixed]
  | succ n ih => rw [T.bare_step, ih, Finset.sum_range_succ]

/-- Local estimates only up to the terminal age N. The same b can be
taken for inverse and complement by taking the larger of the two. -/
structure Bounds (N : ℕ) (a b A : ℝ) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  hA : 0 ≤ A
  inv : ∀ n, n < N → ∀ c, ‖T.inv n c‖ ≤ b * ‖c‖
  comp : ∀ n, n < N → ∀ v : X n, T.P n v = 0 →
    ‖T.P (n+1) (T.A n v)‖ + ‖T.Q (n+1) (T.A n v)‖ ≤ b * ‖v‖
  birth : ∀ n, n < N →
    ‖T.P (n+1) (J n)‖ + ‖T.Q (n+1) (J n)‖ ≤ A * a^n

variable {T J} {N : ℕ} {a b A : ℝ}

theorem back_bound (h : T.Bounds J N a b A) {n : ℕ} (hn : n ≤ N) (c : C) :
    ‖T.back n c‖ ≤ b^n * ‖c‖ := by
  induction n generalizing c with
  | zero => simp [back]
  | succ n ih =>
    calc
      _ ≤ b^n * ‖T.inv n c‖ := ih (Nat.le_of_succ_le hn) _
      _ ≤ b^n * (b * ‖c‖) := mul_le_mul_of_nonneg_left (h.inv n hn c) (pow_nonneg h.hb _)
      _ = _ := by rw [pow_succ, mul_assoc]

def debt (T : Transport X C) (J : ∀ n, X (n+1)) (b : ℝ) (n : ℕ) :=
  b^n * ‖T.remn J n‖

/-- One inequality charges the read and retains the entire complementary
array. This prevents dropping a delayed regeneration from an early birth. -/
theorem charge_step (h : T.Bounds J N a b A) {n : ℕ} (hn : n < N) :
    ‖T.bare J (n+1) - T.bare J n‖ + T.debt J b (n+1) ≤
      b^2 * T.debt J b n + b * A * (b*a)^n := by
  have hs : ‖T.inc J n‖ + ‖T.remn J (n+1)‖ ≤ b * ‖T.remn J n‖ + A * a^n := by
    rw [T.remn_step, inc, drive, map_add, map_add]
    have hq : T.P n (T.remn J n) = 0 := T.PQ _ _
    exact (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
      (by rw [add_add_add_comm]; exact add_le_add (h.comp n hn _ hq) (h.birth n hn))
  rw [T.bare_step J n, add_sub_cancel_left]
  calc
    _ ≤ b^(n+1) * ‖T.inc J n‖ + T.debt J b (n+1) :=
      add_le_add (back_bound h hn _) le_rfl
    _ = b^(n+1) * (‖T.inc J n‖ + ‖T.remn J (n+1)‖) := (mul_add _ _ _).symm
    _ ≤ b^(n+1) * (b * ‖T.remn J n‖ + A * a^n) :=
      mul_le_mul_of_nonneg_left hs (pow_nonneg h.hb _)
    _ = _ := by unfold debt; rw [mul_pow]; ring

end Transport
end XuGap.Sprint02

#print axioms XuGap.Sprint02.Transport.PQ
#print axioms XuGap.Sprint02.Transport.split_step
#print axioms XuGap.Sprint02.Transport.read_step
#print axioms XuGap.Sprint02.Transport.remn_step
#print axioms XuGap.Sprint02.Transport.bare_step
#print axioms XuGap.Sprint02.Transport.bare_sum
#print axioms XuGap.Sprint02.Transport.back_bound
#print axioms XuGap.Sprint02.Transport.charge_step
