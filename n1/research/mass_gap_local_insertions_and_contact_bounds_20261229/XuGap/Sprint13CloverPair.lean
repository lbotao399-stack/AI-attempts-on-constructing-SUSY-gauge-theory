import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
An ordered pair of chiral curvature-gluino rows at fixed original links.
The two spin coordinates are in the paired row frame of Square §1.
No injectivity or rank hypothesis is imposed on the clover realization.
-/

noncomputable section
open ComplexConjugate
namespace XuGap.Sprint13

abbrev Row (S : Type*) := S → Fin 6 → ℂ × ℂ

variable {S A : Type*} [Ring A] [Algebra ℂ A]

/-- Right multiplication of the conjugate row by the two-by-two spin J. -/
def K (u : Row S) : Row S := fun s p => (-conj (u s p).2, conj (u s p).1)

theorem K_sq (u : Row S) : K (K u) = -u := by
  funext s p
  ext <;> simp [K]

theorem K_add (u v : Row S) : K (u + v) = K u + K v := by
  funext s p
  ext <;> simp [K, add_comm]

theorem K_smul (c : ℂ) (u : Row S) : K (c • u) = conj c • K u := by
  funext s p
  ext <;> simp [K]

theorem K_neg (u : Row S) : K (-u) = -K u := by
  funext s p
  simp [K]

/-- Fix the links first. The linear realization includes the actual clover
and the centered letters. CAR gives the last field, also for complex rows. -/
structure Letters (S A : Type*) [Ring A] [Algebra ℂ A] where
  X : Row S →ₗ[ℂ] A
  nil : ∀ u, X u * X u = 0

namespace Letters
variable (L : Letters S A)

def pair (u : Row S) : A := L.X u * L.X (K u)

theorem swap (u v : Row S) : L.X v * L.X u = -(L.X u * L.X v) := by
  have h := L.nil (u + v)
  rw [map_add, add_mul, mul_add, mul_add, L.nil, L.nil, zero_add, add_zero] at h
  exact neg_eq_of_add_eq_zero_right h |>.symm

theorem pair_partner (u : Row S) : L.pair (K u) = L.pair u := by
  simp only [pair, K_sq, map_neg, mul_neg, L.swap u (K u), neg_neg]

theorem duplicate (u : Row S) : L.pair u * L.pair (K u) = 0 := by
  unfold pair
  rw [← mul_assoc, mul_assoc (L.X u), L.nil, mul_zero, zero_mul]

theorem pair_sum (u v : Row S) :
    L.pair (u + v) + L.pair (u + -v) = L.pair u + L.pair v + (L.pair u + L.pair v) := by
  simp only [pair, K_add, K_neg, map_add, map_neg, add_mul, mul_add, neg_mul, mul_neg]
  abel

theorem pair_I (v : Row S) : L.pair (Complex.I • v) = L.pair v := by
  simp only [pair, K_smul, Complex.conj_I, map_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul, neg_mul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- Four rotations isolate the ordered word, with no untouched diagonal
in the triangle estimate. In particular the sign of the imaginary part is positive. -/
theorem polarize (x y : Row S) :
    (4 : ℂ) • (L.X x * L.X y) =
      (L.pair (x + -K y) - L.pair (x + K y)) +
      Complex.I • (L.pair (x + Complex.I • (-K y)) - L.pair (x + -(Complex.I • (-K y)))) := by
  have h (u v : Row S) :
      L.pair (u + v) - L.pair (u + -v) =
      (2 : ℂ) • (L.X u * L.X (K v) + L.X v * L.X (K u)) := by
    simp only [pair, K_add, K_neg, map_add, map_neg, add_mul, mul_add, neg_mul, mul_neg, two_smul]
    abel
  rw [h x (Complex.I • (-K y))]
  have h' := h x (-K y)
  rw [neg_neg] at h'
  rw [h']
  simp only [two_smul]
  simp only [K_smul, K_neg, K_sq, neg_neg, Complex.conj_I, map_neg, map_smul, mul_smul_comm,
    smul_mul_assoc, smul_add, smul_smul, neg_mul, mul_neg, Complex.I_mul_I, one_smul, neg_smul, smul_neg]
  module

end Letters
end XuGap.Sprint13

#print axioms XuGap.Sprint13.K_sq
#print axioms XuGap.Sprint13.K_add
#print axioms XuGap.Sprint13.K_smul
#print axioms XuGap.Sprint13.K_neg
#print axioms XuGap.Sprint13.Letters.swap
#print axioms XuGap.Sprint13.Letters.pair_partner
#print axioms XuGap.Sprint13.Letters.duplicate
#print axioms XuGap.Sprint13.Letters.pair_sum
#print axioms XuGap.Sprint13.Letters.pair_I
#print axioms XuGap.Sprint13.Letters.polarize
