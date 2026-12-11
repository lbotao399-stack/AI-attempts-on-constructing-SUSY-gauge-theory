import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D06CollarBankTest156

noncomputable def witness (a b c d : ℝ) : ℝ := (a - b) * (c - d) / 2

theorem swapInner (a b c d : ℝ) : witness b a c d = -witness a b c d := by
  unfold witness; ring

theorem swapBoth (a b c d : ℝ) : witness b a d c = witness a b c d := by
  unfold witness; ring

-- One common selected-pair average is invariant under global relabeling.
-- It is not the product of independently averaged pair statistics.
noncomputable def threeAverage (x y z u v w : ℝ) : ℝ :=
  (witness x y u v + witness x z u w + witness y z v w) / 3

theorem threeSwap01 (x y z u v w : ℝ) :
    threeAverage y x z v u w = threeAverage x y z u v w := by
  unfold threeAverage witness; ring

theorem threeSwap12 (x y z u v w : ℝ) :
    threeAverage x z y u w v = threeAverage x y z u v w := by
  unfold threeAverage witness; ring

-- Finite density test for the displayed overlap. No claims about moments.
theorem testOverlap {ι : Type*} [Fintype ι] (p q signal : ι → ℝ) :
    ∑ i, min (p i) (q i) ≤ ∑ i, if 0 < signal i then q i else p i := by
  apply Finset.sum_le_sum
  intro i _
  by_cases h : 0 < signal i
  · simp only [ite_eq_left h]; exact min_le_right _ _
  · simp only [ite_eq_right h]; exact min_le_left _ _

theorem wrongSignSquare {m s : ℝ} (hm : 0 ≤ m) (hs : s ≤ 0) :
    m ^ 2 ≤ (s - m) ^ 2 := by
  nlinarith [sq_nonneg s, mul_nonpos_of_nonneg_of_nonpos hm hs]

-- Geometric sequence algebra underlying the one-dimensional normal integral.
-- This does not formalize Fourier inversion on the torus.
theorem normalRecurrence (A z C : ℝ) (h : A * z = 1 + z^2) (n : ℕ) :
    A * (C * z^(n+1)) - C * z^n - C * z^(n+2) = 0 := by
  rw [show n+2 = (n+1)+1 by rfl, pow_succ z (n+1), pow_succ z n]
  calc
    _ = C * z^n * (A * z - 1 - z^2) := by ring
    _ = 0 := by rw [h]; ring

theorem normalAtZero (A z : ℝ) (h : A - 2*z ≠ 0) :
    A * (1 / (A - 2*z)) - 2 * (1 / (A - 2*z) * z) = 1 := by
  calc
    _ = (A - 2*z) / (A - 2*z) := by ring
    _ = 1 := div_self h

#print axioms swapInner
#print axioms swapBoth
#print axioms threeSwap01
#print axioms threeSwap12
#print axioms testOverlap
#print axioms wrongSignSquare
#print axioms normalRecurrence
#print axioms normalAtZero
end D06CollarBankTest156
