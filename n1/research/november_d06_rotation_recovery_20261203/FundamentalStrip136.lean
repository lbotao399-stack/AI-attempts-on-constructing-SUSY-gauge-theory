import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace D06FundamentalStrip136

/-- The finite component polarization at the common central link.
Only the sum of the four reflected coefficients has the true
invariant positive transfer-square interpretation. -/
theorem componentPolarization {ι : Type*} [Fintype ι]
    (x y z : ι → ℝ) :
    (∑ a, (x a-y a)^2) =
      (∑ a, (x a-z a)^2) + (∑ a, (y a-z a)^2) -
      2*(∑ a, (x a-z a)*(y a-z a)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  ring

/-- The trace against a diagonal coordinate projector of a square AA*
is a sum of nonnegative squares; colored open A need not commute with
the projector. This is the finite real-matrix algebra, not the physical
infinite angular Hilbert trace argument. -/
theorem projectedSquare {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : Finset ι) (A : ι → κ → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j, (A i j)^2 := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

/-- A small signed error survives true dyadic doubling only polynomially.
This checks the actual recurrence; it does not assert reflection positivity
of the compressed measure. -/
theorem dyadicError (D : ℕ → ℝ) (e : ℝ)
    (hr : ∀ k, D (k+1) ≤ 2*D k+e) (k : ℕ) :
    D k ≤ (2:ℝ)^k * (D 0+e)-e := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      D (k+1) ≤ 2*D k+e := hr k
      _ ≤ 2*((2:ℝ)^k*(D 0+e)-e)+e := by linarith
      _ = (2:ℝ)^(k+1)*(D 0+e)-e := by rw [pow_succ]; ring

/-- A coordinate tree edge requires at most three straight strips;
Minkowski followed by this inequality prices their sum of square roots. -/
theorem threeStripSquared (a b c : ℝ) :
    (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c)]

/-- Rounded block size between the balancing root and twice that root
pays at most three times the balanced entropy scale. The Gaussian KL,
cut counting, and genuine strip input are analytic. -/
theorem roundedBalance (A B L x : ℝ) (hA : 0 < A)
    (hx : 0 < x) (hL : x ≤ L)
    (hL2 : L ≤ 2*x) (heq : B = A*x^2) :
    A*L+B/L ≤ 3*A*x := by
  have hLp : 0 < L := lt_of_lt_of_le hx hL
  have h1 : A*L ≤ 2*A*x := by
    calc
      A*L ≤ A*(2*x) := mul_le_mul_of_nonneg_left hL2 hA.le
      _ = 2*A*x := by ring
  have h2 : B/L ≤ A*x := by
    apply (div_le_iff₀ hLp).mpr
    rw [heq]
    have h := mul_le_mul_of_nonneg_left hL (mul_nonneg hA.le hx.le)
    nlinarith
  linarith

/-- If the balancing root is smaller than one, the raw single-link
capacity is already no greater than the balanced square-root scale. -/
theorem smallRootBalance (A B x : ℝ) (hA : 0 ≤ A)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (heq : B = A*x^2) : B ≤ A*x := by
  have hsq : x^2 ≤ x := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]
  rw [heq]
  exact mul_le_mul_of_nonneg_left hsq hA

#print axioms componentPolarization
#print axioms projectedSquare
#print axioms dyadicError
#print axioms threeStripSquared
#print axioms roundedBalance
#print axioms smallRootBalance
end D06FundamentalStrip136
