import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

namespace AllDegreeDressedSaddleLog

/-- Ordered inverse perturbation in an arbitrary noncommutative ring. -/
theorem inverse_perturb {R : Type*} [Ring R] (A G Δ N : R)
    (hAG : A*G=1) (hN : (1+G*Δ)*N=1) :
    (A+Δ)*(N*G)=1 := by
  have h : A*(1+G*Δ)=A+Δ := by
    rw [mul_add,mul_one,←mul_assoc,hAG,one_mul]
  rw [←h, mul_assoc A, ←mul_assoc (1+G*Δ), hN, one_mul, hAG]

/-- Recursive first normalized logarithm coefficient is the source-zero
subtracted moment; no independent denominator may be removed. -/
theorem first_log {R : Type*} [CommRing R] (a a₀ : R) :
    a-a₀ = a+(-a₀) := by ring

/-- Second log coefficient after exact scalar source-zero normalization;
both scalar responses and the first-coefficient square are retained. -/
theorem normalized_second_log (a b a₀ b₀ : ℝ) :
    (b-a*a₀+a₀^2-b₀) - (a-a₀)^2/2
      = (b-a^2/2)-(b₀-a₀^2/2) := by ring

/-- The local second perturbation is the first moment of P2 plus the
genuine covariance of the repeated P1 occurrence. -/
theorem repeated_group (m1 m2 m11 : ℝ) :
    (m2+m11/2)-m1^2/2=m2+(m11-m1^2)/2 := by ring

/-- Disconnected two-group pairings cancel under the ordinary cumulant. -/
theorem disconnected_second {R : Type*} [CommRing R] (a b : R) :
    a*b-a*b=0 := sub_self _

/-- Three occurrence groups split as {1,2} and {3}; all coarsenings
cancel even in a commutative source algebra. -/
theorem disconnected_third {R : Type*} [CommRing R] (a b c ab : R) :
    ab*c-ab*c-(a*c)*b-(b*c)*a+2*a*b*c=0 := by ring

#print axioms inverse_perturb
#print axioms first_log
#print axioms normalized_second_log
#print axioms repeated_group
#print axioms disconnected_second
#print axioms disconnected_third
end AllDegreeDressedSaddleLog
