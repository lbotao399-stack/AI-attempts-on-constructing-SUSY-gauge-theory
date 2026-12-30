import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace DotG2201
/-- Scalar kernel of the iterated conditional exponential-moment bound.
The probabilistic step supplying hstep is separate. -/
theorem moment_iter (a : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h₀ : a 0 ≤ 1) (hstep : ∀ n, a (n + 1) ≤ r * a n) :
    ∀ n, a n ≤ r ^ n := by
  intro n
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    calc
      a (n + 1) ≤ r * a n := hstep n
      _ ≤ r * r ^ n := mul_le_mul_of_nonneg_left ih hr
      _ = r ^ (n + 1) := by rw [pow_succ, mul_comm (r ^ n) r]

/-- Exact ordered 2×2 CAR contact correction. -/
theorem ordered_contact {R : Type*} [CommRing R]
    (b11 b12 b21 b22 a21 : R) :
    (b11*b22+b12*a21)-(b11*b22-b12*b21) = b12*(a21+b21) := by
  ring

end DotG2201

#print axioms DotG2201.moment_iter
#print axioms DotG2201.ordered_contact
