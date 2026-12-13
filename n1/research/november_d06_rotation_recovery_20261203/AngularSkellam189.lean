import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- Finite algebra for the unmarked fourth-moment comparison. Not a
   formalization of interacting probabilities or the cutoff limit. -/
namespace D06.R189

theorem fourth_guard (x : ℚ) (hx : 0 ≤ x) :
    (1+x)^4 ≤ 8*(1+x^4) := by
  have h : 0 ≤ (x-1)^2 * (7*x^2+10*x+7) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith only [h, show 8*(1+x^4)-(1+x)^4 = (x-1)^2 * (7*x^2+10*x+7) by ring]

/-- Binomial expansion of the difference of two i.i.d. Poisson counts.
    The four raw moments are introduced explicitly. -/
theorem fourth_difference (u : ℚ) :
    2*(u^4+6*u^3+7*u^2+u)
      -8*(u^3+3*u^2+u)*u +6*(u^2+u)^2 = 2*u + 12*u^2 := by
  ring

theorem skellam_scale (t : ℚ) :
    2*(t/4) + 12*(t/4)^2 = t/2 + 3*t^2/4 := by
  ring

theorem spectral_calendar
    (alpha eta supportLog : ℚ) (hs : supportLog = 1/60 + 3*eta-alpha) :
    (-1/15-12*eta) + 4*supportLog = -4*alpha := by
  rw [hs]
  ring

theorem weak_power :
    ((547 : ℚ)/16) - 8 - 11/5 - 2/5 = 1887/80 := by
  norm_num

#print axioms fourth_guard
#print axioms fourth_difference
#print axioms skellam_scale
#print axioms spectral_calendar
#print axioms weak_power
end D06.R189
