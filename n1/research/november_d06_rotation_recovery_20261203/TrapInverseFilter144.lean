import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06TrapInverseFilter144

/-- The rational parametrization of the Chebyshev stretching length. -/
theorem stretchedRatio (s : ℝ) (hs1 : s≠1) (hs2 : s≠-1) :
 ((1+s)/(1-s)+(1-s)/(1+s))/2=(1+s^2)/(1-s^2) := by
  have h1 : 1-s≠0 := by intro h; apply hs1; linarith
  have h2 : 1+s≠0 := by intro h; apply hs2; linarith
  have h3 : 1-s^2≠0 := by
    have hh : (1-s)*(1+s) ≠ 0 := mul_ne_zero h1 h2
    convert hh using 1; ring
  field_simp
  ring

/-- Scalar action of a Chebyshev recurrence on an honest eigenvector,
without assuming an orthogonal basis for another operator. -/
def cheb (s : ℝ) : ℕ → ℝ
| 0 => 1
| 1 => s
| n+2 => 2*s*cheb s (n+1)-cheb s n

theorem chebOne (n : ℕ) : cheb 1 n=1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        change 2*1*cheb 1 (n+1)-cheb 1 n=1
        rw [ih (n+1) (by omega), ih n (by omega)]
        norm_num

/-- If a fixed matrix satisfies U v=s v, the finite filtered recurrence
evolves exactly as its scalar counterpart on v. Here A is the actual
left action, e.g. a matrix acting on the coordinate space. -/
theorem chebEigen {M : Type*} [AddCommGroup M] [Module ℝ M]
  (A : M →ₗ[ℝ] M) (x : M) (s : ℝ) (h : A x=s • x) (u : ℕ→M)
  (h0 : u 0=x) (h1 : u 1=A x)
  (h2 : ∀ n, u (n+2)=(2:ℝ) • A (u (n+1))-u n) (n : ℕ) :
  u n=cheb s n • x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa [cheb] using h0
    | succ n =>
      cases n with
      | zero => simpa [cheb, h] using h1
      | succ n =>
        rw [h2, ih (n+1) (by omega), ih n (by omega), map_smul, h,
            smul_smul, smul_smul, ←sub_smul]
        congr 1
        change 2*cheb s (n+1)*s-cheb s n=2*s*cheb s (n+1)-cheb s n
        ring

/-- Fraction of failed disjoint trials: the loss in exponent converts
from singular scale s to eigenvalue scale s^2. -/
theorem tailExponent (y : ℝ) (k : ℕ) : (y^2)^k=y^(2*k) := by
  rw [pow_mul]

#print axioms stretchedRatio
#print axioms chebOne
#print axioms chebEigen
#print axioms tailExponent
end D06TrapInverseFilter144
