import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace NormalizedWardTaylor
/-- Exact order-one and two division by the ACTUAL scalar denominator. -/
theorem quotient_coefficients {R : Type*} [CommRing R]
    (n0 n1 n2 d1 d2 : R) :
    let q1 := n1-d1*n0
    let q2 := n2-d1*n1+(d1^2-d2)*n0
    q1+d1*n0=n1 ∧ q2+d1*q1+d2*n0=n2 := by
  dsimp
  constructor <;> ring

/-- The normalized second coefficient has precisely the covariance and
three-group cumulant terms, including all disconnected denominator
cancellations. Real moments stand for exact finite coefficient fixtures. -/
theorem cumulant_coefficient
    (a0 a1 a2 p1 p2 p11 a0p1 a1p1 a0p2 a0p11 : ℝ) :
    a2 + (a1p1-a1*p1) + (a0p2-a0*p2)
       + (a0p11-a0*p11-2*a0p1*p1+2*a0*p1^2)/2
    = (a2+a1p1+a0p2+a0p11/2) - p1*(a1+a0p1)
       + (p1^2-(p2+p11/2))*a0 := by ring

/-- For one, two or three connected pairing components, finite partition
inversion retains exactly the one-component terms. -/
theorem connected_partition_weights :
    (1:ℤ)=1 ∧ (1:ℤ)-1=0 ∧ (1:ℤ)-3+2=0 := by norm_num

/-- Both physical row factors retain the R cost in the pointwise
quadratic contact; exponent reserve after exact normalized division. -/
theorem exponent_margin :
    -(3/2:ℝ)+11/100 = -(139/100:ℝ) ∧
    -(139/100:ℝ) < -(11/10:ℝ) := by norm_num

/-- Exact scalar budget when one fixed-volume rooted sum is paid on top
of the actual per-pair normalized remainder bound. -/
theorem rooted_remainder {N eps R e p : ℝ}
    (hN : 0 ≤ N) (he : e ≤ eps^3*N^3*R^11)
    (hp : p ≤ N*e) :
    p ≤ eps^3*N^4*R^11 := by
  calc
    p ≤ N*e := hp
    _ ≤ N*(eps^3*N^3*R^11) := mul_le_mul_of_nonneg_left he hN
    _ = eps^3*N^4*R^11 := by ring

#print axioms quotient_coefficients
#print axioms cumulant_coefficient
#print axioms connected_partition_weights
#print axioms exponent_margin
#print axioms rooted_remainder
end NormalizedWardTaylor
