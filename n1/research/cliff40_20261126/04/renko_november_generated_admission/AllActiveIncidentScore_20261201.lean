import Std

/-!
Exact integer (equivalently, common-denominator rational) certificates for
the incident-star Ward budget. The analytic hypotheses are derived in the
companion note. Standard Lean only.
-/
namespace AllActiveIncidentScore

/-- Quaternion radial identity, in homogenized coordinates on the sphere. -/
theorem imagSquarePrice (d u v2 : Int) (sphere : u*u + v2 = d*d) :
    v2 + (d-u)*(d-u) = 2*(d*(d-u)) := by
  simp only [Int.sub_mul, Int.mul_sub] at *
  rw [Int.mul_comm u d]
  omega

/-- When m represents the variance of the selected imaginary coordinate,
three-colour isotropy and Cauchy--Schwarz give the Fisher price. Rational
variables may all be scaled by a common positive denominator. -/
theorem fisherPrice (meanTrace imagVariance fisher eps : Int)
    (hF : 0 ≤ fisher)
    (isotropy : 3*imagVariance ≤ 2*eps)
    (cs : meanTrace*meanTrace ≤ imagVariance*fisher) :
    3*(meanTrace*meanTrace) ≤ 2*(eps*fisher) := by
  have h := Int.mul_le_mul_of_nonneg_right isotropy hF
  simp only [Int.mul_assoc] at h
  omega

/-- The distinct marks can have either sign. Only their signed Ward sum is
used in choosing a partner. -/
theorem sevenPartners (f : Fin 7 → Int) (I : Int)
    (ward : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 = I) :
    ∃ j, I ≤ 7*f j := by
  by_cases h : ∃ j, I ≤ 7*f j
  · exact h
  · have bad (j : Fin 7) : 7*f j < I := by
      have hn : ¬ I ≤ 7*f j := fun h0 => h ⟨j, h0⟩
      omega
    have h0 := bad 0
    have h1 := bad 1
    have h2 := bad 2
    have h3 := bad 3
    have h4 := bad 4
    have h5 := bad 5
    have h6 := bad 6
    omega

/-- The quantitative distinct-pair certificate after Haar integration.
Every variable has units of the same cleared moment denominator. -/
theorem distinctPairPrice (f : Fin 7 → Int) (I meanTrace imagVariance eps : Int)
    (hI : 0 ≤ I) (hε : 0 ≤ eps)
    (isotropy : 3*imagVariance ≤ 2*eps)
    (cs : meanTrace*meanTrace ≤ imagVariance*I)
    (ward : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 = I) :
    ∃ j, 3*(meanTrace*meanTrace) ≤ 14*(eps*(f j)) := by
  obtain ⟨j,hj⟩ := sevenPartners f I ward
  have hf := fisherPrice meanTrace imagVariance I eps hI isotropy cs
  have hp := Int.mul_le_mul_of_nonneg_left hj hε
  rw [← Int.mul_assoc eps, Int.mul_comm eps 7, Int.mul_assoc] at hp
  exact ⟨j, by omega⟩

#print axioms imagSquarePrice
#print axioms fisherPrice
#print axioms sevenPartners
#print axioms distinctPairPrice

end AllActiveIncidentScore
