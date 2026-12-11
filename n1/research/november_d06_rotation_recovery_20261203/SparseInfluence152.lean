import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace D06SparseInfluence152
variable {ι : Type*} [Fintype ι]

-- Row i lists the sensitivity of the conditional AT i to changes AT j.
def rowOp (A : ι → ι → ℝ) (u : ι → ℝ) (i : ι) : ℝ := ∑ j, A i j * u j

-- Bound the tilted rows against a positive *decaying* barrier H.
theorem rowBarrier (A : ι → ι → ℝ) (u H : ι → ℝ) (c q : ℝ)
    (a : ∀ i j, 0 ≤ A i j) (hc : 0 ≤ c) (hu : ∀ j, u j ≤ c * H j)
    (hrow : ∀ i, rowOp A H i ≤ q * H i) (i : ι) :
    rowOp A u i ≤ c * q * H i := by
  calc
    _ ≤ ∑ j, A i j * (c * H j) := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hu j) (a i j)
    _ = c * rowOp A H i := by
      unfold rowOp
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ c * (q * H i) := mul_le_mul_of_nonneg_left (hrow i) hc
    _ = _ := by ring

-- Finite comparison kernel (I + A + ... + A^{n-1}) b.
def response (A : ι → ι → ℝ) (b : ι → ℝ) : ℕ → ι → ℝ
  | 0 => fun _ => 0
  | n+1 => fun i => b i + rowOp A (response A b n) i

theorem neumannBarrier (A : ι → ι → ℝ) (b H : ι → ℝ) (c : ℝ)
    (a : ∀ i j, 0 ≤ A i j) (hc : 0 ≤ c) (hH : ∀ i, 0 ≤ H i)
    (hb : ∀ i, b i ≤ c * H i) (hrow : ∀ i, rowOp A H i ≤ (1/2:ℝ) * H i) :
    ∀ n i, response A b n i ≤ 2 * c * H i := by
  intro n
  induction n with
  | zero => intro i; exact mul_nonneg (mul_nonneg (by norm_num) hc) (hH i)
  | succ n ih =>
    intro i
    have h := rowBarrier A (response A b n) H (2*c) (1/2) a
      (mul_nonneg (by norm_num) hc) ih hrow i
    change b i + rowOp A (response A b n) i ≤ _
    linarith [hb i]

-- The l¹ contraction for oscillations uses TRANSPOSE on oscillations,
-- row sums of A; this identity fixes the comparison orientation.
theorem transposePair (A : ι → ι → ℝ) (u v : ι → ℝ) :
    ∑ j, (∑ i, A i j * u i) * v j = ∑ i, u i * rowOp A v i := by
  simp only [rowOp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

theorem trueMixedPressure (Z X Y XY : ℝ) (h : Z ≠ 0) :
    XY / Z - X / Z * (Y / Z) = (XY*Z-X*Y)/(Z*Z) := by
  field_simp
#print axioms rowBarrier
#print axioms neumannBarrier
#print axioms transposePair
#print axioms trueMixedPressure
end D06SparseInfluence152
