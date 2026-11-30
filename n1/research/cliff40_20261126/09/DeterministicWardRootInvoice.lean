import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace DeterministicWardRootInvoice
open scoped BigOperators

/-- Every coordinate of a minimal-displacement lifted monotone path lies
in a single midpoint native ball even at separation B+6. -/
theorem one_ball_midpoint (B d x : ℕ) (hB : 6≤B) (hd : d≤B+6) (hx : x≤d) :
    x≤d/2+B ∧ d/2≤x+B := by omega

/-- Exact infinite max-shell cardinal polynomial in dimension four. -/
theorem shell_four (d : ℤ) : (2*d+1)^4-(2*d-1)^4 = 64*d^3+16*d := by ring

/-- Count a fixed spatial anchor set before the amplitude sum; a
coefficientwise uniform envelope does not require a B-dependent census. -/
theorem rooted_shell_price {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) (bound : ℝ) (M : ℕ)
    (hb : 0≤bound) (ha : ∀ i ∈ s, a i≤bound) (hm : s.card≤M) :
    (∑ i ∈ s,a i)≤M*bound := by
  calc
    _ ≤ ∑ _i ∈ s,bound := Finset.sum_le_sum ha
    _ = s.card*bound := by simp
    _ ≤ M*bound := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hb

/-- Group/residue decomposition keeps order in an associative matrix ring. -/
theorem block_residue {R : Type*} [Monoid R] (A : R) (n m j : ℕ) :
    A^(n*m+j)=(A^m)^n*A^j := by rw [pow_add,Nat.mul_comm n m,pow_mul]

/-- Exact finite quotient inverse at fixed marked degree, no norm gate.
A is minus the degree-at-least-two offsite coefficient. -/
theorem finite_quotient_inverse {R : Type*} [Ring R] (A : R) (m : ℕ)
    (h : A^(m+1)=0) : (1-A)*(∑ k ∈ Finset.range (m+1), A^k)=1 := by
  have htel : ∀ n : ℕ, (1-A)*(∑ k ∈ Finset.range n, A^k)=1-A^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ,mul_add,ih,sub_mul,one_mul,pow_succ']
        abel
  rw [htel,h,sub_zero]

/-- In each grouped logarithm trace, n root slots compensate the exact
1/(n m+j) denominator by 1/m. -/
theorem log_root_denominator (n m j : ℕ) (hm : 0<m) (hj : 0<j) :
    (n:ℝ)/((n*m+j:ℕ):ℝ)≤1/(m:ℝ) := by
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hj' : (0:ℝ)<j := by exact_mod_cast hj
  have hn' : (0:ℝ)≤n := by positivity
  have hden : 0<((n*m+j:ℕ):ℝ) := by positivity
  apply (div_le_div_iff₀ hden hm').2
  push_cast
  linarith

#print axioms one_ball_midpoint
#print axioms shell_four
#print axioms rooted_shell_price
#print axioms block_residue
#print axioms finite_quotient_inverse
#print axioms log_root_denominator
end DeterministicWardRootInvoice
