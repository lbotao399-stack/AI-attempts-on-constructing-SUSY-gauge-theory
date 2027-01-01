import Std

namespace WeakSpatial

/-- Number of dyadic growth failures before index n. -/
def failures (M : Nat) (u : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => failures M u n + if M * u n < u (n+1) then 1 else 0

theorem growth (M : Nat) (u : Nat → Nat)
    (mono : ∀ n, u n ≤ u (n+1)) (n : Nat) :
    u 0 * M ^ failures M u n ≤ u n := by
  induction n with
  | zero => simp [failures]
  | succ n ih =>
    rw [failures]
    split
    · rename_i h
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ M]
      exact Nat.le_trans (Nat.mul_le_mul_left M ih) (Nat.le_of_lt h)
    · exact Nat.le_trans ih (mono n)

theorem twoSigns (M n : Nat) (u v : Nat → Nat)
    (mu : ∀ i, u i ≤ u (i+1)) (mv : ∀ i, v i ≤ v (i+1)) :
    (u 0*v 0)*M^(failures M u n + failures M v n) ≤ u n * v n := by
  rw [Nat.pow_add, Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul (growth M u mu n) (growth M v mv n)

/-- The seed has squared Hilbert–Schmidt mass b, rank at most r,
and the low single values are trimmed at b/(4r). -/
def trim (r b : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (if b ≤ 4*r*y then y else 0) + trim r b ys

theorem trimLoss (r b : Nat) (ys : List Nat) :
    4*r*ys.sum ≤ ys.length*b + 4*r*trim r b ys := by
  induction ys with
  | nil => simp [trim]
  | cons y ys ih =>
    rw [trim,List.length_cons,List.sum_cons,Nat.mul_add,Nat.succ_mul ys.length b,Nat.mul_add]
    split
    · omega
    · rw [Nat.mul_zero]
      omega

theorem seed (r : Nat) (ys : List Nat)
    (hr : 0 < r) (rank : ys.length ≤ r) :
    3*ys.sum ≤ 4*trim r ys.sum ys := by
  have h := Nat.le_trans (trimLoss r ys.sum ys)
    (Nat.add_le_add_right (Nat.mul_le_mul_right ys.sum rank) _)
  rw [Nat.mul_comm 4 r, Nat.mul_assoc, Nat.mul_assoc r 4] at h
  rw [← Nat.mul_add] at h
  have m := Nat.le_of_mul_le_mul_left h hr
  omega

/-- Retained mass and high-energy compression yield at least half
as many trial lines, even after rounding. -/
theorem trials (b m bad good unit : Nat)
    (hm : 3*b ≤ 4*m) (hb : 4*bad ≤ m) (hg : m ≤ bad + good*unit) :
    9*b ≤ 16*(good*unit) ∧ b ≤ 2*(good*unit) := by
  omega

end WeakSpatial
