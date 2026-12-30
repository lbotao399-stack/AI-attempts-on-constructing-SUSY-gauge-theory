import Std

namespace ShellCount

/-- The successive image spaces charge one outer shell per power. -/
theorem growth (d : Nat → Nat) (q s k : Nat)
    (h₀ : d 0 ≤ q) (h : ∀ i, i < k → d (i+1) ≤ d i + s) :
    d k ≤ q + k*s := by
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    have ha := ih (fun i hi => h i (by omega))
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.le_trans (h k (by omega)) (Nat.add_le_add_right ha s)

/-- The frequency parameter times the real dimension dominates the
rank budget times the log of the floor cost. -/
theorem budget (r b : Nat) (h : r ≤ b) :
    (r^4 + b*r^3)*b*r ≤ 2*(r^4*b^2) := by
  have h₁ : r^4 ≤ b*r^3 := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_right _ h
  have h₂ := Nat.mul_le_mul_right r (Nat.mul_le_mul_right b
    (Nat.add_le_add_right h₁ (b*r^3)))
  refine Nat.le_trans h₂ (Nat.le_of_eq ?_)
  rw [← Nat.two_mul, show r^4 = r*r^3 by rw [Nat.pow_succ'], Nat.pow_two]
  ac_rfl

theorem half (small large n : Nat) (h : large*2 < n)
    (hn : small+large=n) : (n+1)/2 ≤ small := by omega

theorem rate (r b : Nat) (h : b^2 ≤ r^3) : b^4 ≤ r^6 := by
  have h₁ := Nat.mul_le_mul h h
  rw [← Nat.pow_add, ← Nat.pow_add] at h₁
  exact h₁

end ShellCount
