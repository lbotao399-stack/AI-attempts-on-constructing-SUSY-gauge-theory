import GoT.Defs

/-!
# A ring identity for a localized odd error and the opposite global charge
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

theorem jacobi_error {A : Type} [Ring A] {v w q x d e : A}
    (a : x * v = w * x) (b : x * w = v * x)
    (c : q * v - w * q = d) (c' : q * w - v * q = e)
    (h : x * d = -e * x) :
    (q * x + x * q) * v = v * (q * x + x * q) := by
  rw [add_mul, mul_assoc q, mul_assoc x, a, sub_eq_iff_eq_add.mp c,
    mul_add x, h, ← mul_assoc x, b, ← mul_assoc q, sub_eq_iff_eq_add.mp c']
  noncomm_ring

theorem local_error {A : Type} [Ring A] {v w q x z d e : A}
    (a : (x - z) * v = w * (x - z)) (b : (x - z) * w = v * (x - z))
    (c : q * v - w * q = d) (c' : q * w - v * q = e)
    (h : (x - z) * d = -e * (x - z)) :
    (q * x + x * q) * v - v * (q * x + x * q) =
    (q * z + z * q) * v - v * (q * z + z * q) := by
  have s := jacobi_error a b c c' h
  rw [mul_sub, sub_mul, sub_add_sub_comm, sub_mul, mul_sub] at s
  rw [← sub_eq_zero, sub_sub_sub_comm, s, sub_self]

#print axioms LocalStress.jacobi_error
#print axioms LocalStress.local_error
end LocalStress
