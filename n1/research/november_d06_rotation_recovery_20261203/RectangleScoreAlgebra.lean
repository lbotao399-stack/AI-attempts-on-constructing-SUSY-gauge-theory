import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! R94 finite/deterministic helpers. These statements do not formalize the
Wilson measure, integrated Bochner estimate, Gram bounds or D06 itself. -/
namespace D06R94

/-- For length at most L and N>2L, the negative periodic displacement
cannot represent another positive dictionary length. -/
theorem separatedWrap (N L i j : ℕ) (h : 2*L<N) (hi : i≤L) (hj : j≤L) :
    i ≠ N-j := by omega

/-- For length ell>=2, exact short-side displacement is not plus or minus one. -/
theorem notTransverseUnit (N L ell : ℕ) (h : 2*L<N) (h₁ : 2≤ell) (h₂ : ell≤L) :
    ell ≠ 1 ∧ ell ≠ N-1 := by omega

/-- Exact three-slot annihilator: the two non-elementary rectangle families
are disjoint, even when the coefficients have nontrivial phases. -/
theorem cancelCorner {R : Type*} [AddCommGroup R] (e a b : R) :
    (e+a+b)-a-b=e := by abel

/-- A lower bound for an isolated corner costs only a fixed factor in the
sum of squares of the three orthonormal-coordinate slots. -/
theorem cornerSquare (a b c : ℝ) : (a-b-c)^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a+b),sq_nonneg (a+c),sq_nonneg (b-c)]

/-- Moving a left tangent onto the next link by the inverse adjoint preserves
the differentiated adjacent product. No derivative of the frame is taken. -/
theorem slideAlong {R : Type*} [Ring R] (t c d e : R) (hc : c*d=1) :
    c*((d*t*c)*e)=t*(c*e) := by
  calc
    _ = (c*d)*t*(c*e) := by noncomm_ring
    _ = _ := by rw [hc,one_mul]

/-- For real scalar traces, a near-identity first moment controls the square
which survives in the color-paired mixed Hessian. -/
theorem traceSquareFloor (i : ℝ) : 1-2*i ≤ (1-i)^2 := by nlinarith [sq_nonneg i]

/-- With a frozen transported frame S=C T D (D=C^{-1}), moving S through
the return rail yields the same-color cyclic trace expression. No commutation
of arbitrary SU(2) factors is used. -/
theorem transportedInsertion {R : Type*} [Ring R] (t u c d : R) (hd : d*c=1) :
    t*u*(c*t*d)*c = t*(u*c)*t := by
  calc
    _ = t*(u*c)*t*(d*c) := by noncomm_ring
    _ = _ := by rw [hd,mul_one]

/-- Squared mixed derivative per selected Hessian block after real/imag split. -/
theorem threeColorMass (x y c : ℝ) :
    3*((x*c/4)^2+(y*c/4)^2)=(3/16)*(x^2+y^2)*c^2 := by ring

def partialGeom {R : Type*} [Ring R] (u : R) : ℕ → R
  | 0 => 0
  | j+1 => partialGeom u j + u^j

/-- Neumann iteration in an arbitrary (possibly noncommutative) ring. -/
theorem inversePolynomial {R : Type*} [Ring R] (u : R) (j : ℕ) :
    (1-u)*partialGeom u j = 1-u^j := by
  induction j with
  | zero => simp [partialGeom]
  | succ j ih =>
    simp only [partialGeom,mul_add,ih,sub_mul,one_mul,pow_succ']
    noncomm_ring

/-- One spectral contraction raised to integer powers has its true exponential bound. -/
theorem dampPower (s : ℝ) (hs : s≤1) (j : ℕ) :
    (1-s)^j ≤ Real.exp (-(j:ℝ)*s) := by
  have h : 1-s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  calc
    _ ≤ (Real.exp (-s))^j := pow_le_pow_left₀ (by linarith) h j
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- The doubled polynomial residual is the square of the attenuation. -/
theorem doubleResidual (g p u : ℝ) (hp : g*p=1-u) :
    1-g*(2*p-p*g*p)=u^2 := by
  calc
    _ = (1-g*p)^2 := by ring
    _ = _ := by rw [hp]; ring

/-- Floor choice of the polynomial degree leaves a nonwrapping support buffer. -/
theorem degreeBuffer (j r d : ℕ) (hr : 0<r) (hd : (j+2)*r≤d) : (j+1)*r<d := by
  calc
    _ < (j+2)*r := Nat.mul_lt_mul_of_pos_right (by omega) hr
    _ ≤ _ := hd

theorem exponentBudget :
    (5*(1/32:ℚ) < 1/2) ∧ (1/2-5*(1/32:ℚ)=11/32) ∧
    (5*(1/10:ℚ)=1/2) ∧ (2+5*(1/32:ℚ) = 69/32) := by norm_num

#print axioms separatedWrap
#print axioms notTransverseUnit
#print axioms cancelCorner
#print axioms cornerSquare
#print axioms slideAlong
#print axioms traceSquareFloor
#print axioms transportedInsertion
#print axioms threeColorMass
#print axioms inversePolynomial
#print axioms dampPower
#print axioms doubleResidual
#print axioms degreeBuffer
#print axioms exponentBudget
end D06R94
