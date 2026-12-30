import Std

namespace BallTrace

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumTo f n + f n

theorem segment (f : Nat → Nat) (i j b : Nat) (h : i ≤ j)
    (step : ∀ k, i ≤ k → k < j → f k ≤ b) :
    sumTo f j + i*b ≤ sumTo f i + j*b := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      exact Nat.le_refl _
    have hij : i ≤ j := by omega
    have hf := step j hij (Nat.lt_succ_self j)
    have hp := ih hij (fun k h1 h2 => step k h1 (by omega))
    rw [sumTo, Nat.succ_mul]
    omega

theorem sumShells (g : Nat → Nat) (b e k : Nat)
    (hg : ∀ i, i < k → 4^i * g i ≤ b + 4^i * e) :
    sumTo g k ≤ 2*b+k*e := by
  suffices h : 4^k * sumTo g k + 2*b ≤ 4^k * (2*b+k*e) by
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) h)
      (Nat.pow_pos (by decide))
  induction k with
  | zero => simp [sumTo]
  | succ k ih =>
    have hp := ih (fun i hi => hg i (by omega))
    have hx := hg k (Nat.lt_succ_self k)
    rw [sumTo, Nat.pow_succ, Nat.succ_mul k e]
    simp only [Nat.mul_add, Nat.mul_assoc]
    simp only [Nat.mul_add] at hp
    have t (v : Nat) : 4^k * (4*v) = 4 * (4^k*v) := by ac_rfl
    simp only [t]
    omega

theorem threeSteps (a b c d r p e : Nat)
    (h₁ : r*a ≤ p*b + r*e)
    (h₂ : r*b ≤ p*c + r*e)
    (h₃ : r*c ≤ p*d + r*e) :
    (r*r*r)*a ≤ (p*p*p)*d + (p*p*r + p*r*r + r*r*r)*e := by
  have x := Nat.mul_le_mul_left (r*r) h₁
  have y := Nat.mul_le_mul_left (r*p) h₂
  have z := Nat.mul_le_mul_left (p*p) h₃
  simp only [Nat.mul_add, Nat.add_mul] at x y z ⊢
  rw [show (r*r*r)*a = r*r*(r*a) by ac_rfl,
      show p*p*p*d = p*p*(p*d) by ac_rfl,
      show p*p*r*e = p*p*(r*e) by ac_rfl,
      show p*r*r*e = r*p*(r*e) by ac_rfl,
      show r*r*r*e = r*r*(r*e) by ac_rfl]
  rw [show r*r*(p*b) = r*p*(r*b) by ac_rfl] at x
  rw [show r*p*(p*c) = p*p*(r*c) by ac_rfl] at y
  omega

end BallTrace
