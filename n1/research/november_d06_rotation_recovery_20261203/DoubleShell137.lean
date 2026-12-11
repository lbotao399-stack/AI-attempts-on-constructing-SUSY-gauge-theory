import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
namespace D06DoubleShell137

/-- The exact finite joint-measure duality underlying adjoint channel replay.
The f regression is the normalized conditional expectation; its defining
weighted first moment is the only hypothesis. No outcome densities are dropped. -/
theorem channelDual {U J : Type*} (us : Finset U) (js : Finset J)
    (p : U → ℝ) (k : U → J → ℝ) (f : U → ℝ) (r ef g : J → ℝ)
    (h : ∀ j ∈ js, ∑ u ∈ us, p u * k u j * f u = r j * ef j) :
    (∑ u ∈ us, p u * f u * (∑ j ∈ js, k u j * g j)) =
      ∑ j ∈ js, r j * ef j * g j := by
  calc
    _ = ∑ u ∈ us, ∑ j ∈ js, (p u * k u j * f u) * g j := by
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ = ∑ j ∈ js, ∑ u ∈ us, (p u * k u j * f u) * g j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro j hj; rw [← Finset.sum_mul, h j hj]

/-- Squared Cauchy bound plus the two quadratic form bounds yields the
full adjoint-channel contraction (as opposed to its square root). -/
theorem channelNorm (B L vf vg : ℝ) (hB : 0 ≤ B)
    (hcg : 0 ≤ vg) (hf : vf ≤ B) (hg : vg ≤ B)
    (hcs : L^2 ≤ vf*vg) : L ≤ B := by
  have : vf*vg ≤ B*B := mul_le_mul hf hg hcg hB
  nlinarith

/-- Telescoping intermediate contrasts on a sequence of DIFFERENT shells;
the quantities can be evaluated scalar probes of noncommuting operations. -/
theorem telescoping (n : ℕ) (f high : ℕ → ℝ) :
    f 0 - ∑ j ∈ Finset.range n, (high j - f (j+1)) =
    f n + ∑ j ∈ Finset.range n, (f j - high j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-- Uniform relative contraction compounded, without independence. -/
theorem lowIteration (u : ℕ → ℝ) (hu : ∀ n, u (n+1) ≤ u n / 2) (n : ℕ) :
    (2:ℝ)^n * u n ≤ u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hu n
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^n by positivity)
    rw [pow_succ]; nlinarith

/-- Insert the two source replacements in their respective exterior test.
These four numbers may already include the original thermal normalization. -/
theorem pairError (qq fq ff A B : ℝ)
    (hx : |qq-fq| ≤ A) (hy : |fq-ff| ≤ B) : |qq-ff| ≤ A+B := by
  calc
    |qq-ff| = |(qq-fq)+(fq-ff)| := by ring_nf
    _ ≤ |qq-fq| + |fq-ff| := abs_add_le _ _
    _ ≤ A+B := add_le_add hx hy

#print axioms channelDual
#print axioms channelNorm
#print axioms telescoping
#print axioms lowIteration
#print axioms pairError
end D06DoubleShell137
