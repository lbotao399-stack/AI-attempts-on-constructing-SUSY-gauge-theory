import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Pure algebra and exponent bookkeeping for R98. No estimate of a Wilson
field, Fourier derivative, or covariance is imported as an axiom. -/
namespace D06R98

/-- Multiplying parity factors under an involution in the correct order. -/
theorem conjugationMul {R : Type*} [Ring R] (O A B : R) (hO : O*O=1) :
    O*(A*B)*O=(O*A*O)*(O*B*O) := by
  calc
    _ = O*A*(1:R)*B*O := by noncomm_ring
    _ = O*A*(O*O)*B*O := by rw [hO]
    _ = _ := by noncomm_ring

theorem oddEvenParity {R : Type*} [Ring R] (O A B : R) (hO : O*O=1)
    (hA : O*A*O = -A) (hB : O*B*O = B) :
    O*(A*B)*O = -(A*B) := by rw [conjugationMul O A B hO,hA,hB,neg_mul]

theorem oddOddParity {R : Type*} [Ring R] (O A B : R) (hO : O*O=1)
    (hA : O*A*O = -A) (hB : O*B*O = -B) :
    O*(A*B)*O = A*B := by rw [conjugationMul O A B hO,hA,hB,neg_mul_neg]

/-- A cyclic additive trace into a real vector space vanishes on odd terms. -/
theorem oddTrace {R : Type*} [Ring R] (O A : R) (hO : O*O=1)
    (tr : R →+ ℚ) (hcyc : ∀ x y : R, tr (x*y)=tr (y*x))
    (hA : O*A*O = -A) : tr A = 0 := by
  have ht : tr (O*A*O) = tr A := by
    calc
      _ = tr (O*(O*A)) := hcyc (O*A) O
      _ = tr ((O*O)*A) := by rw [mul_assoc]
      _ = tr A := by rw [hO,one_mul]
  rw [hA,map_neg] at ht
  linarith

/-- The resolvent product with a central imaginary scalar c = i tau. -/
theorem plusMinusProduct {R : Type*} [Ring R] (H c : R) (hc : H*c=c*H) :
    (H-c)*(H+c)=H^2-c^2 := by
  calc
    _ = H*H+H*c-c*H-c*c := by noncomm_ring
    _ = _ := by rw [hc]; noncomm_ring

theorem imaginarySignAdjoint {R : Type*} [Ring R] [StarRing R] (H c : R)
    (hh : star H=H) (hc : star c = -c) : star (H-c) = H+c := by
  rw [star_sub,hh,hc,sub_neg_eq_add]

theorem adjointBorn {R : Type*} [Ring R] [StarRing R] (G D : R) (hD : star D=D) :
    star (G*D*G*D*G) = star G*D*star G*D*star G := by
  simp only [star_mul,hD]; noncomm_ring

/-- Pair the two orientations. This is the exact discrete endpoint
    difference identity, prior to any bounds. -/
theorem orientationDifference {R : Type*} [Ring R] (a b c d : R) :
    a*b-c*d=(a-c)*b+c*(b-d) := by noncomm_ring

theorem threeDifference {R : Type*} [Ring R] (a b c x y z : R) :
    a*b*c-x*y*z=(a-x)*b*c+x*(b-y)*c+x*y*(c-z) := by noncomm_ring

/-- Power slope controls finite higher Born orders; no infinite series. -/
theorem bornExponentDifference (g t j : ℚ) :
    (1-(j+1)/2+g*(2*(j+1)-3-t))-(1-j/2+g*(2*j-3-t)) = -1/2+2*g := by ring

theorem bornExponentMonotone (g t j : ℚ) (hg : g < 1/4) (hj : 3 ≤ j) :
    1-j/2+g*(2*j-3-t) ≤ -1/2+g*(3-t) := by
  have hh : (-1/2+2*g)*(j-3) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  nlinarith

theorem taylorBelowFifth (g t : ℚ) (hg : 0 ≤ g) (hg' : g < 1/5) (ht : 1/2 ≤ t) :
    -1/2+g*(3-t)<0 := by
  have h : g*(t-1/2) ≥ 0 := mul_nonneg hg (by linarith)
  nlinarith

theorem finiteRemainderSlope (g eta K : ℚ) :
    (1-(K+2)/2+g*(K+1+(K+2)*(1+eta))) -
    (1-(K+1)/2+g*(K+(K+1)*(1+eta))) = -1/2+g*(2+eta) := by ring

theorem finiteRemainderNegative (g eta K : ℚ) (h : g*(2+eta) < 1/2) :
    1-(K+2)/2+g*(K+1+(K+2)*(1+eta)) < 1-(K+1)/2+g*(K+(K+1)*(1+eta)) := by
  have h' := finiteRemainderSlope g eta K
  linarith

theorem endpointPowers (b : ℚ) :
    3-(3-b/2)=b/2 ∧ 3-(1-b/2)=2+b/2 ∧
    3+(2+b/2)-4=1+b/2 ∧ 4-(b/2+(1+b/2))=3-b := by
  exact ⟨by ring, by ring, by ring, by ring⟩

#print axioms conjugationMul
#print axioms oddEvenParity
#print axioms oddOddParity
#print axioms oddTrace
#print axioms plusMinusProduct
#print axioms imaginarySignAdjoint
#print axioms adjointBorn
#print axioms orientationDifference
#print axioms threeDifference
#print axioms bornExponentDifference
#print axioms bornExponentMonotone
#print axioms taylorBelowFifth
#print axioms finiteRemainderSlope
#print axioms finiteRemainderNegative
#print axioms endpointPowers
end D06R98
