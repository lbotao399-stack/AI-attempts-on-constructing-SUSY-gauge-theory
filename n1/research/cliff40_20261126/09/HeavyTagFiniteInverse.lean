import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace HeavyTagFiniteInverse

def poly {R : Type*} [Ring R] (x : R) : ℕ → R
  | 0 => 1
  | n+1 => 1 - x * poly x n

theorem geom_left {R : Type*} [Ring R] (x : R) (n : ℕ) :
    poly x n * (1+x) = 1 - (-x)^(n+1) := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    simp only [poly, sub_mul, one_mul, mul_assoc, ih]
    rw [show (-x)^(n+1+1)=(-x)*(-x)^(n+1) by exact pow_succ' _ _]
    noncomm_ring

theorem geom_right {R : Type*} [Ring R] (x : R) (n : ℕ) :
    (1+x) * poly x n = 1 - (-x)^(n+1) := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [poly]
    calc
      (1+x) * (1-x*poly x n) = 1+x-x*((1+x)*poly x n) := by noncomm_ring
      _ = _ := by rw [ih, show (-x)^(n+1+1)=(-x)*(-x)^(n+1) by exact pow_succ' _ _]; noncomm_ring

theorem finite_inverse {R : Type*} [Ring R] (x : R) (n : ℕ)
    (h : x^(n+1)=0) :
    (1+x)*poly x n=1 ∧ poly x n*(1+x)=1 := by
  have hn : (-x)^(n+1)=0 := by rw [neg_pow, h, mul_zero]
  exact ⟨by rw [geom_right, hn, sub_zero], by rw [geom_left, hn, sub_zero]⟩

theorem factor_order {R : Type*} [Ring R] (A L D : R) (h : A*L=1) :
    A+D = A*(1+L*D) := by
  rw [mul_add, mul_one, ← mul_assoc, h, one_mul]

theorem inverse_order {R : Type*} [Ring R] (A L D : R) (n : ℕ)
    (h : A*L=1) (h' : L*A=1) (hn : (L*D)^(n+1)=0) :
    (A+D)*(poly (L*D) n*L)=1 ∧ (poly (L*D) n*L)*(A+D)=1 := by
  have f := factor_order A L D h
  obtain ⟨hr,hl⟩ := finite_inverse (L*D) n hn
  constructor
  · rw [f, ← mul_assoc, mul_assoc A, hr, mul_one, h]
  · rw [f, ← mul_assoc, mul_assoc _ L A, h', mul_one, hl]

#print axioms geom_left
#print axioms geom_right
#print axioms finite_inverse
#print axioms factor_order
#print axioms inverse_order
end HeavyTagFiniteInverse
