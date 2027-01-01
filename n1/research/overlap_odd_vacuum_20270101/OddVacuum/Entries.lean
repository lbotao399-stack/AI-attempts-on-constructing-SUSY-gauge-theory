import OddVacuum.Quadratic
import SeaDisk.Imaginary

/-! The two elementary factors act by a shift and a nonnegative quadratic convolution. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexOrder
open Polynomial SeaDisk
namespace OddVacuum

def entries (P : ℂ[X]) (i : ℕ) := (P.coeff i).re

variable {P : ℂ[X]} {z : ℂ}

theorem entries_nn (h : Bright P) (i : ℕ) : 0 ≤ entries P i :=
  (Complex.nonneg_iff.mp (h i)).1

theorem entries_X (P : ℂ[X]) : entries (X * P) = shift (entries P) := by
  funext i
  cases i with
  | zero => simp [entries,shift]
  | succ i => rw [entries, coeff_X_mul]; rfl

theorem entries_quad (h : 0 ≤ z) (P : ℂ[X]) :
    entries ((X^2 + C z) * P) = fun i =>
      shift (shift (entries P)) i + z.re * entries P i := by
  rw [add_mul, sq, mul_assoc, ← entries_X, ← entries_X]
  funext i
  have ez : z.im = 0 := by rw [axis_norm h]; rfl
  simp only [entries,coeff_add,coeff_C_mul,Complex.add_re,Complex.mul_re,
    ez,zero_mul,sub_zero]

theorem step_X (h : Bright P) (b : Stride (entries P)) :
    Stride (entries (X*P)) := by
  rw [entries_X]
  exact b.shifted (entries_nn h)

theorem step_quad (h : Bright P) (b : Stride (entries P)) (q : 0 ≤ z) :
    Stride (entries ((X^2+C z)*P)) := by
  rw [entries_quad q]
  exact b.quadratic (entries_nn h) (Complex.nonneg_iff.mp q).1

end OddVacuum

#print axioms OddVacuum.entries_nn
#print axioms OddVacuum.entries_X
#print axioms OddVacuum.entries_quad
#print axioms OddVacuum.step_X
#print axioms OddVacuum.step_quad
