import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace RestrictedWardOrderedJets
/-- The exact second ordered derivative of a normalized scalar mean:
the two differentiated mark terms, differentiated score and 3-cumulant. -/
theorem mixed_response_coeff
    (a a1 a2 a12 w1 w2 w12 w1w2 aw1 aw2 a1w2 a2w1 aw12 aw1w2 : ℝ) :
    a12 + (a1w2-a1*w2) + (a2w1-a2*w1) + (aw12-a*w12)
      + (aw1w2-aw1*w2-aw2*w1-a*w1w2+2*a*w1*w2)
    = (a12+a1w2+a2w1+aw12+aw1w2)
      - w1*(a2+aw2) - w2*(a1+aw1)
      + (2*w1*w2-w12-w1w2)*a := by ring

/-- Two physical F_* factors can be hit at most once EACH for the
purpose of the 1/g loss, regardless of derivative multiplicity. -/
theorem two_factor_loss (r n1 n2 : ℕ) (h : n1+n2 ≤ r) :
    (if n1=0 then 0 else 1)+(if n2=0 then 0 else 1) ≤ min r 2 := by
  apply le_min
  · by_cases h1 : n1=0
    · by_cases h2 : n2=0
      · simp [h1,h2]
      · have h2p : 0<n2 := Nat.pos_of_ne_zero h2
        simp only [h1,h2,if_true,if_false,zero_add]
        omega
    · have h1p : 0<n1 := Nat.pos_of_ne_zero h1
      by_cases h2 : n2=0
      · simp only [h1,h2,if_true,if_false,add_zero]
        omega
      · have h2p : 0<n2 := Nat.pos_of_ne_zero h2
        simp only [h1,h2,if_false]
        omega
  · by_cases h1 : n1=0 <;> by_cases h2 : n2=0 <;> simp [h1,h2]

/-- The literal original threshold supplies one epsilon per ordered test.
With R=β^.01 the worst exponent is the second derivative, −1.35. -/
theorem scaled_rate_small (r : ℕ) (hr : r ≤ 2) :
    -(3+(r:ℝ)-min (r:ℝ) 2)/2+(11+2*(r:ℝ))/100 ≤ -(135/100:ℝ) := by
  have hh : (r:ℝ) ≤ 2 := by exact_mod_cast hr
  rw [min_eq_left hh]
  linarith

theorem scaled_rate_large (r : ℕ) (hr : 2 ≤ r) :
    -(3+(r:ℝ)-min (r:ℝ) 2)/2+(11+2*(r:ℝ))/100 ≤ -(135/100:ℝ) := by
  have hh : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  rw [min_eq_right hh]
  linarith

/-- Up to r newly inserted actual score groups each cost R². -/
theorem score_power (R : ℝ) (r : ℕ) :
    R^11 * (R^2)^r = R^(11+2*r) := by
  rw [← pow_mul, ← pow_add]

#print axioms mixed_response_coeff
#print axioms two_factor_loss
#print axioms scaled_rate_small
#print axioms scaled_rate_large
#print axioms score_power
end RestrictedWardOrderedJets
