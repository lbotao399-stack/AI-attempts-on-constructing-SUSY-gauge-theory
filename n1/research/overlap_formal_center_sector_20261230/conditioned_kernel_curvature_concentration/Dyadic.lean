import Std

namespace FiveCuts

def noise (a b e : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => a * noise a b e n + b^(n+1)*e

theorem iterate (a b e n : Nat) (x : Nat → Nat)
    (h : ∀ i, i < n → b*x i ≤ a*x (i+1) + b*e) :
    b^n*x 0 ≤ a^n*x n + noise a b e n := by
  induction n generalizing x with
  | zero => simp [noise]
  | succ n ih =>
    have ht := ih (fun j => x (j+1)) (fun i hi => h (i+1) (by omega))
    have h₁ := Nat.mul_le_mul_left (b^n) (h 0 (by omega))
    have h₂ := Nat.mul_le_mul_left a ht
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ, Nat.mul_left_comm,
        ← Nat.mul_assoc (b^n) b, ← Nat.pow_succ] at h₁
    rw [Nat.mul_add, ← Nat.mul_assoc a (a^n), ← Nat.pow_succ'] at h₂
    rw [noise, ← Nat.add_assoc]
    exact Nat.le_trans h₁ (Nat.add_le_add_right h₂ _)

theorem indexBound (m j : Nat) (h : m < j) :
    2*m+3*(j-1)<5*j := by omega

theorem five (a b e j : Nat) (s : Nat → Nat → Nat)
    (h : ∀ i, i < 5 → ∀ k, j ≤ k → b*s i (5*k) ≤ a*s (i+1) k + b*e) :
    b^5*s 0 (3125*j) ≤ a^5*s 5 j + noise a b e 5 := by
  have h₁ := iterate a b e 5 (fun i => s i (5^(5-i)*j)) (by
    intro i hi
    have eq : 5-i=5-(i+1)+1 := by omega
    have hj : j ≤ 5^(5-(i+1))*j := by
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    change b * s i (5^(5-i) * j) ≤ a * s (i+1) (5^(5-(i+1))*j) + b*e
    rw [eq, Nat.pow_succ', Nat.mul_assoc]
    exact h i hi _ hj)
  simpa using h₁

def sums (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sums f n + f n

/-- Blocks with endpoints 16^i J gain 2^-i from j^(-5/4). -/
theorem shells (f : Nat → Nat) (M E n : Nat)
    (h : ∀ i, i < n → 2^i * f i ≤ M + 2^i*E) :
    sums f n ≤ 2*M + n*E := by
  suffices hs : 2^n*sums f n + 2*M ≤ 2^n*(2*M+n*E) by
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) hs)
      (Nat.pow_pos (by decide))
  induction n with
  | zero => simp [sums]
  | succ n ih =>
    have hp := ih (fun i hi => h i (by omega))
    have he := h n (by omega)
    rw [sums, Nat.pow_succ', Nat.succ_mul n E]
    simp only [Nat.mul_add, Nat.mul_assoc] at hp ⊢
    omega

end FiveCuts
