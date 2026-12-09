import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-! Finite algebra for the local Wilson–Majorana mass-trace component.
No physical spectral limit, Gaussian identification, or uniform cutoff claim. -/
namespace D06MassTrace
open scoped BigOperators

/-- The one-slice square does not require commutation with the transfer. -/
theorem polarCenteredSquare {R : Type*} [Ring R] (u v g z : R)
    (hu : u*v=1) : (v*(g-z)*u)^2 = v*(g-z)^2*u := by
  simp only [pow_two, mul_assoc, ← mul_assoc u v, hu, one_mul]

/-- For U=t I-i sigma.u/2 at unit norm, Tr_Ad(U)=4t²-1. -/
theorem adjointDeficit {R : Type*} [CommRing R] (t a b c : R)
    (h : 4*t^2+a^2+b^2+c^2=4) :
    3-(4*t^2-1)=a^2+b^2+c^2 := by linear_combination -h

/-- Product-minus-linearization error; no commutativity assumed in the word. -/
theorem loopPairRemainder {R : Type*} [Ring R] (x y : R) :
    x*y-1-(x-1)-(y-1)=(x-1)*(y-1) := by noncomm_ring

/-- A spatial 2-form in three dimensions, represented by its Hodge dual:
the numerator of the spatial projector is a sum of squared minors. -/
theorem spatialNumerator {R : Type*} [CommRing R] (a b c x y z : R) :
    (a^2+b^2+c^2)*(x^2+y^2+z^2)-(a*x+b*y+c*z)^2 =
      (a*y-b*x)^2+(a*z-c*x)^2+(b*z-c*y)^2 := by ring

/-- Sum of the axis projectors on spatial 2-forms is twice the identity. -/
theorem axisProjectorSum {R : Type*} [CommRing R] (x y z : R) :
    (y^2+z^2)+(x^2+z^2)+(x^2+y^2)=2*(x^2+y^2+z^2) := by ring

/-- Signed zeroth-mode jumps of the Poisson recurrence. With r=e^-E this
normalizes the t=0 coefficient, rather than inferring it from t>0. -/
theorem greenOrigin {R : Type*} [CommRing R] (r : R) :
    (1+r^2)*1-r*(r+r)=1-r^2 := by ring

/-- Three independent exchangeable Gaussian colours. A,D are single-colour
variances divided by 4; K is the single-colour covariance divided by 4.
Hypothesis encoded in the LHS is Wick's two-variable fourth moment. -/
theorem wickThree {R : Type*} [CommRing R] (A D K : R) :
    3*((4*A)*(4*D)+2*(4*K)^2)+6*((4*A)*(4*D))
      -(3*(4*A))*(3*(4*D))=96*K^2 := by ring

/-- Rank-one factorization inside Tr[V(p)V(q)] on a pair of Gram rows;
pick v, z as conjugates of u, w in the complex specialization.
Summing in both row indices gives the Hilbert-Schmidt square. -/
theorem gramRowContraction {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (u v w z : ι → R) :
    (∑ i ∈ s, ∑ j ∈ s, (u i * v j)*(w j*z i)) =
      (∑ i ∈ s, u i*z i)*(∑ j ∈ s, v j*w j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem conjugateNormSq {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (x y : R) :
    0 ≤ x*x+y*y := by nlinarith [sq_nonneg x, sq_nonneg y]

/-- Univariate integration certificate: expand r³(1-r)⁴/4 and integrate
termwise from 0 to 1. Its value is the two-variable simplex moment. -/
theorem radialExpansion (r : ℚ) :
    r^3*(1-r)^4/4=(r^3-4*r^4+6*r^5-4*r^6+r^7)/4 := by ring

theorem radialSimplex : ((1/4-4/5+6/6-4/7+1/8)/4 : ℚ)=1/1120 := by norm_num
theorem massThresholdFactor : (96/(36*1120) : ℚ)=1/420 := by norm_num

/-- Tilting a positive finite spectral ruler by its compact clock turns the
kth polynomial test into the (k+1)st Laplace sample. -/
theorem tiltedClock {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (w r : ι → R) (k : ℕ) :
    (∑ i ∈ s, (w i*r i)*(r i)^k)=∑ i ∈ s, w i*(r i)^(k+1) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

#print axioms polarCenteredSquare
#print axioms adjointDeficit
#print axioms loopPairRemainder
#print axioms spatialNumerator
#print axioms axisProjectorSum
#print axioms greenOrigin
#print axioms wickThree
#print axioms gramRowContraction
#print axioms conjugateNormSq
#print axioms radialExpansion
#print axioms radialSimplex
#print axioms massThresholdFactor
#print axioms tiltedClock
end D06MassTrace
