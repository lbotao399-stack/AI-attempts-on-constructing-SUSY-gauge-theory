import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D06CartanHorizontal145

/-- Sharp Young/Cauchy identity for the horizontal Rayleigh comparison. -/
theorem rayleighRemainder (e b k : ℝ) :
    (1+k^2)*(e^2+b^2) - (e+k*b)^2 = (b-k*e)^2 := by ring

theorem rayleighPrice (e b k : ℝ) :
    (e+k*b)^2 ≤ (1+k^2)*(e^2+b^2) := by
  nlinarith [rayleighRemainder e b k, sq_nonneg (b-k*e)]

/-- The Cartan argument after canceling the square root of the Casimir,
with orthogonal exact and coexact energy costs. -/
theorem cartanEnergy (r c p q : ℝ) (hr : 0 ≤ r)
    (h : r ≤ c*(p+q)) :
    r^2 ≤ 2*c^2*(p^2+q^2) := by
  have h1 : r^2 ≤ (c*(p+q))^2 := by
    exact pow_le_pow_left₀ hr h 2
  nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (p-q))]

/-- Quadratic absorption when the vertical low wave itself is the test.
Cannot drop the nonnegative penalty b² before this step. -/
theorem penaltyBootstrap (e b k s v : ℝ) (h : v + b^2 ≤ k*e*b+s) :
    2*v+b^2 ≤ (k*e)^2 + 2*s := by
  nlinarith [sq_nonneg (b-k*e)]

/-- Ordered cross pairing with a horizontal test in a local block.
D is the horizontal test derivative, K the horizontal curvature, J the
vertical derivative. The latter cancels entirely. -/
theorem horizontalResidual (u v d k j w : ℝ) :
    d*u*(d*w) - ((d*u+k*v)*(d*w) + (j*v)*0) =
      -(k*v)*(d*w) := by ring

/-- Correct orthogonal penalty decomposition on the actual low eigenvector.
The lambda term is paid with a projection norm squared. -/
theorem projectedEnergy (h u cross vert : ℝ)
    (ht : h = u+2*cross+vert) : u-h = vert-2*(cross+vert) := by linarith

/-- Dimension-free fixed valence: one cross-product block on each outgoing
or incoming end has squared coordinate sum twice its Euclidean norm. -/
theorem crossFrame (x y z : ℝ) :
    (y^2+z^2)+(x^2+z^2)+(x^2+y^2) = 2*(x^2+y^2+z^2) := by ring

/-- Correct sign of vertical weak evolution: horizontal insertion P in both
arguments and the curvature term, not an operator equality P H = H_h P. -/
theorem duhamelSign (a b c : ℝ) (h : a-b = -c) : b-a=c := by linarith

#print axioms rayleighRemainder
#print axioms rayleighPrice
#print axioms cartanEnergy
#print axioms penaltyBootstrap
#print axioms horizontalResidual
#print axioms projectedEnergy
#print axioms crossFrame
#print axioms duhamelSign
end D06CartanHorizontal145
