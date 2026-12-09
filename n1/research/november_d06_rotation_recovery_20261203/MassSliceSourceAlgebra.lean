import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! R90: finite algebra only; no Wilson-measure or continuum conclusion. -/
namespace D06R90
open Matrix

/-- In all finite dimensions, no commutator contributes to the normalized log tangent. -/
theorem logCommutator {n : Type*} [Fintype n] [DecidableEq n]
    (C I D : Matrix n n ℝ) (h : I*C=1) (h' : C*I=1) :
    (I*(C*D-D*C)).trace = 0 := by
  rw [mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, h, one_mul,
    Matrix.trace_mul_cycle', ← Matrix.mul_assoc, h', one_mul, sub_self]

/-- Trace invariance under a mass-independent invertible shear (not assumed commuting). -/
theorem shearTrace {n : Type*} [Fintype n] [DecidableEq n]
    (S T A : Matrix n n ℝ) (h : T*S=1) : (S*A*T).trace=A.trace := by
  rw [Matrix.trace_mul_cycle, h, one_mul]

/-- Splitting a subset sum on the last mode: every new weight occurs in half the subsets. -/
theorem holeDoubling (H D T w : ℝ) (h : 2*H=D*T) :
    2*(H+(H+D*w))=(2*D)*(T+w) := by linarith

/-- Scalar part of the orthogonal-axis unit-quaternion commutator and adjoint trace deficit. -/
theorem orthogonalQuaternion (c s : ℝ) (hu : c^2+s^2=1) :
    c^4+2*c^2*s^2-s^4=1-2*s^4 := by
  calc
    _ = (c^2+s^2)^2-2*s^4 := by ring
    _ = _ := by rw [hu]; ring

theorem curvatureDeficit (s : ℝ) :
    3-(4*(1-2*s^4)^2-1)=16*s^4*(1-s^4) := by ring

/-- The weight of each oriented closed walk of length four. -/
theorem lengthFourWeight (z J : ℝ) (hz : z ≠ 0) :
    (1/z)*(1/(2*z))^4*J=J/(16*z^5) := by field_simp; ring

/-- Single-plane Ward-transverse curvature bilinear. -/
theorem wedgePlane (p₁ p₂ q₁ q₂ u₁ u₂ v₁ v₂ : ℝ) :
    (p₁*u₂-p₂*u₁)*(q₁*v₂-q₂*v₁) =
     (p₁*q₁+p₂*q₂)*(u₁*v₁+u₂*v₂)-(p₁*v₁+p₂*v₂)*(q₁*u₁+q₂*u₂) := by ring

/-- Clover averaging cancels both signed odd first moments (orientation already corrected). -/
theorem cloverAverage (f u v : ℝ) :
    ((f+u+v)+(f-u+v)+(f+u-v)+(f-u-v))/4 = f := by ring

/-- For two independent copies, opposite-cap events occur in both orders. -/
theorem twoCap (p q d v : ℝ) (h : 2*v ≥ (p*q)*d^2+(q*p)*d^2) :
    v ≥ (p*q)*d^2 := by nlinarith

theorem sparseVariance {n : ℕ} (v : Fin n → ℝ) (b : ℝ) (h : ∀ i, b ≤ v i) :
    (n : ℝ)*b ≤ ∑ i, v i := by
  simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => h i)

/-- A bounded nonnegative observable loses at most epsilon times its range
under a transfer comparison with the displayed expectation error. -/
theorem preserveLower (L E E' e M : ℝ) (h : L ≤ E) (err : E-E' ≤ e*M) :
    L-e*M ≤ E' := by linarith

#print axioms logCommutator
#print axioms shearTrace
#print axioms holeDoubling
#print axioms orthogonalQuaternion
#print axioms curvatureDeficit
#print axioms lengthFourWeight
#print axioms wedgePlane
#print axioms cloverAverage
#print axioms twoCap
#print axioms sparseVariance
#print axioms preserveLower
end D06R90
