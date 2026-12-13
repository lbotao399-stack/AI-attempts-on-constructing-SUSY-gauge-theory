import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace D06.R188

/-- At each fixed held coordinate, multiplying by the reference marginal
    gives the joint discrepancy plus the discrepancy of marginal masses. -/

theorem weighted_conditional_entry (a b A B : ℚ)
    (hA : 0 < A) (hB : 0 < B) :
    B * |a / A - b / B| ≤ |a - b| + |B - A| * |a / A| := by
  have e : B * (a / A - b / B) = (a - b) + (B - A) * (a / A) := by
    field_simp; ring
  calc
    B * |a / A - b / B| = |B * (a / A - b / B)| := by
      rw [abs_mul, abs_of_pos hB]
    _ = |(a - b) + (B - A) * (a / A)| := by rw [e]
    _ ≤ |a - b| + |B - A| * |a / A| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul])

theorem path_cost (n : ℕ) (M d e : ℚ) (hM : 0 ≤ M) (hd : 0 ≤ d) :
    2 * M * ((n : ℚ) + 1) * (1 + 2 * n) * d +
        (1 + 2 * n) * M * d + 2 * ((n : ℚ) + 1) * e
      ≤ 4 * ((n : ℚ) + 1)^2 * M * d + 2 * ((n : ℚ) + 1) * e := by
  have h : 0 ≤ M*d := mul_nonneg hM hd
  linarith only [h, show
    (4 * ((n : ℚ) + 1)^2 * M * d + 2 * ((n : ℚ) + 1) * e) -
    (2 * M * ((n : ℚ) + 1) * (1 + 2 * n) * d +
        (1 + 2 * n) * M * d + 2 * ((n : ℚ) + 1) * e) = M*d by ring]

theorem poisson_square (t first factorialSecond : ℚ)
    (h1 : first = t) (h2 : factorialSecond = t*t) :
    factorialSecond + 3 * first + 1 = t^2 + 3*t + 1 := by
  rw [h1,h2]
  ring

/-- Two-hop affine blocks inherit the seam factor of the
    constituent ordered microscopic links, as do direct marked factors. -/
theorem expand_pair_sign (a b x y : ℚ) :
    (a*x)*(b*y) = (a*b)*(x*y) := by ring

/-- Telescoping signs in a short closed word expressed on its lift. -/
theorem seam_telescope (s : ℤ → ℚ) (unit : ∀ x, s x*s x = 1)
    (xs : List ℤ) (a b : ℤ) :
    (List.foldl (fun p x => (p.1 * (s p.2 * s x), x)) (1,a)
      (xs ++ [b])).1 = s a * s b := by
  have go (ys : List ℤ) (y z : ℤ) (u : ℚ) :
      (List.foldl (fun p x => (p.1 * (s p.2 * s x), x)) (u,y)
        (ys ++ [z])).1 = u * (s y * s z) := by
    induction ys generalizing y u with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.cons_append, List.foldl_cons]
      rw [ih]
      calc
        u * (s y * s x) * (s x * s z)
            = (u * (s y * s z)) * (s x * s x) := by ring
        _ = u * (s y * s z) := by rw [unit, mul_one]
  rw [go, one_mul]

#print axioms weighted_conditional_entry
#print axioms path_cost
#print axioms poisson_square
#print axioms expand_pair_sign
#print axioms seam_telescope
end D06.R188
