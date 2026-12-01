import YM.QCD.Lattice.Stencil
import Mathlib.Tactic

/-! Temporal support of positive Majorana cofactor moments on a finite torus.
The block ring includes all spatial, spin and color coordinates on a time slice. -/

namespace WilsonMajorana.Temporal

variable {N : ℕ} [NeZero N] {R : Type*} [Ring R]

/-- A lifted temporal displacement on the cyclic lattice. -/
def Reach (i j : ZMod N) (width : ℕ) : Prop :=
  ∃ k : ℤ, -(width : ℤ) ≤ k ∧ k ≤ width ∧ j = i + k

/-- Every nonzero time block has a displacement of the specified width. -/
def Band (M : Matrix (ZMod N) (ZMod N) R) (width : ℕ) : Prop :=
  ∀ i j, M i j ≠ 0 → Reach i j width

omit [NeZero N] in
private theorem reach_add {i j k : ZMod N} {a b : ℕ}
    (u : Reach i j a) (v : Reach j k b) : Reach i k (a+b) := by
  obtain ⟨x, xl, xr, hx⟩ := u
  obtain ⟨y, yl, yr, hy⟩ := v
  refine ⟨x+y, ?_, ?_, ?_⟩
  · exact_mod_cast (show -((a : ℤ) + b) ≤ x+y by omega)
  · exact_mod_cast (show x+y ≤ (a : ℤ)+b by omega)
  · rw [hy, hx, Int.cast_add, add_assoc]

private theorem term_ne_zero {A B : Matrix (ZMod N) (ZMod N) R} {i j : ZMod N}
    (h : (A*B) i j ≠ 0) : ∃ t, A i t * B t j ≠ 0 := by
  classical
  by_contra! hzero
  exact h (by simp [Matrix.mul_apply, hzero])

theorem band_mul {A B : Matrix (ZMod N) (ZMod N) R} {a b : ℕ}
    (u : Band A a) (v : Band B b) : Band (A*B) (a+b) := by
  intro i j h
  obtain ⟨s, hs⟩ := term_ne_zero h
  exact reach_add (u i s (left_ne_zero_of_mul hs)) (v s j (right_ne_zero_of_mul hs))

theorem band_pow {A : Matrix (ZMod N) (ZMod N) R} (u : Band A 1) (k : ℕ) :
    Band (A^k) k := by
  classical
  induction k with
  | zero =>
    intro i j h
    have e : i = j := by
      by_contra ne
      exact h (by simp [ne])
    exact ⟨0, by simp, by simp, by simp [e]⟩
  | succ k ih => simpa [pow_succ] using band_mul ih u

/-- The Wilson spin factors kill two consecutive forward or backward hops. -/
theorem spin_product (gamma U V : R) (square : gamma*gamma = 1)
    (commutes : U*gamma = gamma*U) :
    ((1-gamma)*U)*((1+gamma)*V) = 0 := by
  have reorder : U*(1+gamma) = (1+gamma)*U := by simp [mul_add, add_mul, commutes]
  have opp : (1-gamma)*(1+gamma) = 0 := by simp [sub_mul, mul_add, square]
  calc
    _ = (1-gamma)*(U*(1+gamma))*V := by simp only [mul_assoc]
    _ = (1-gamma)*((1+gamma)*U)*V := by rw [reorder]
    _ = ((1-gamma)*(1+gamma))*(U*V) := by simp only [mul_assoc]
    _ = 0 := by rw [opp, zero_mul]

/-- The two outer path terms are the only ones outside temporal width one. -/
theorem wilson_square_band {A B : Matrix (ZMod N) (ZMod N) R}
    (u : Band A 1) (v : Band B 1)
    (forward : ∀ i, A i (i+1) * B (i+1) (i+1+1) = 0)
    (backward : ∀ i, A i (i-1) * B (i-1) (i-1-1) = 0) : Band (A*B) 1 := by
  intro i j h
  obtain ⟨s, hs⟩ := term_ne_zero h
  obtain ⟨x, xl, xr, hx⟩ := u i s (left_ne_zero_of_mul hs)
  obtain ⟨y, yl, yr, hy⟩ := v s j (right_ne_zero_of_mul hs)
  have eqsum : j = i + ((x+y : ℤ) : ZMod N) := by rw [hy, hx, Int.cast_add, add_assoc]
  have notpos : ¬(x = 1 ∧ y = 1) := by
    rintro ⟨rfl, rfl⟩
    apply hs
    simpa [hy, hx] using forward i
  have notneg : ¬(x = -1 ∧ y = -1) := by
    rintro ⟨rfl, rfl⟩
    apply hs
    simpa [hy, hx, sub_eq_add_neg] using backward i
  exact ⟨x+y, by omega, by omega, eqsum⟩

/-- For the oriented cofactor, cofactor times precision is a scalar identity,
including at singular fields. Temporal width zero suffices for this theorem. -/
theorem cofactor_moment_band {K A B : Matrix (ZMod N) (ZMod N) R}
    (cofactor : Band (K*A) 0) (adjoint : Band B 1) (square : Band (A*B) 1)
    (j : ℕ) : Band (K*(A*B)^(j+1)) (j+1) := by
  have b := band_mul (band_mul cofactor adjoint) (band_pow square j)
  simpa [pow_succ', mul_assoc, Nat.add_comm] using b

end WilsonMajorana.Temporal

namespace YM.QCD.Lat

open Lattice Wilson

/-- The forward and backward length-two words in the submitted Wilson stencil
times its adjoint, with the donor's actual shift, spin frame and four seams. -/
theorem diagonal_hops_vanish {n : Side} (t : Site n) (U : Grid n) (a : Axis) :
    ((onSpin n (lo a)*shift t U a)*(onSpin n (hi a)*shift t U a) = 0) ∧
    ((onSpin n (hi a)*star (shift t U a))*(onSpin n (lo a)*star (shift t U a)) = 0) := by
  have combine (X Y : Spike) (T : Sheet n) (h : Commute T (onSpin n Y)) :
      (onSpin n X*T)*(onSpin n Y*T) = onSpin n (X*Y)*(T*T) := by
    rw [← mul_assoc, mul_assoc (onSpin n X), h.eq, ← mul_assoc, on_spin_mul, mul_assoc]
  constructor
  · rw [combine _ _ _ (shift_spin ..), vanish, on_spin_zero, zero_mul]
  · rw [combine _ _ _ (back_spin ..), vanish', on_spin_zero, zero_mul]

end YM.QCD.Lat

#print axioms YM.QCD.Lat.advance_star
#print axioms YM.QCD.Lat.hop_u
#print axioms YM.QCD.Lat.diagonal_hops_vanish
#print axioms WilsonMajorana.Temporal.spin_product
#print axioms WilsonMajorana.Temporal.wilson_square_band
#print axioms WilsonMajorana.Temporal.cofactor_moment_band
