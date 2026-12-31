import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

/-- Finite scalar geometric majorant used after Cauchy's coefficient estimate. -/
def geomMajorant (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 1 + x * geomMajorant x n

theorem geomMajorant_le_two (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1/2) :
    ∀ n, geomMajorant x n ≤ 2 := by
  intro n
  induction n with
  | zero => norm_num [geomMajorant]
  | succ n ih =>
    rw [geomMajorant]
    calc
      1 + x * geomMajorant x n ≤ 1 + x * 2 := add_le_add_right (mul_le_mul_of_nonneg_left ih hx0) 1
      _ ≤ 1 + (1/2) * 2 := add_le_add_right (mul_le_mul_of_nonneg_right hx (show (0 : ℝ) ≤ 2 by norm_num)) 1
      _ = 2 := by norm_num

theorem cubicTailMajorant (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1/2) (n : ℕ) :
    x^3 * geomMajorant x n ≤ 2 * x^3 := by
  calc
    x^3 * geomMajorant x n ≤ x^3 * 2 := mul_le_mul_of_nonneg_left (geomMajorant_le_two x hx0 hx n) (pow_nonneg hx0 _)
    _ = 2 * x^3 := mul_comm _ _

#print axioms geomMajorant_le_two
#print axioms cubicTailMajorant
