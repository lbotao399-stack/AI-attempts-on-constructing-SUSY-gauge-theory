import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Finite algebra checks only, not the Wilson local limit, cross-scale limit,
conditional law, Fourier multiplier bound or a theorem about the mass source. -/
namespace D06.SoftCurvature110
theorem decimation (u : ℂ) :
    u^3 - 1 = (u-1)*(1+u+u^2) := by ring

theorem cochain (g si sj sk wi wj wk fij fjk fik : ℂ) :
    (si*wi)*(g*sj*sk*fjk) - (sj*wj)*(g*si*sk*fik) + (sk*wk)*(g*si*sj*fij)
      = g*si*sj*sk*(wi*fjk-wj*fik+wk*fij) := by ring

theorem fourthAlias (c : ℝ) : 3*(19+8*c)/81 = 1-4*(2-2*c)/27 := by ring

theorem polarizationBudget (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 1) (hb' : b ≤ 1) : 0 ≤ a*b ∧ a*b ≤ 1 :=
  ⟨mul_nonneg ha hb, by nlinarith [mul_nonneg ha (sub_nonneg.mpr hb')]⟩

/-- Quadratic singlet regression loss after multiplying quantities by (s+w)^2. -/
theorem regression (s w t : ℝ) :
    (s+w)^2*(6*s^2-12*t*s^2+6*t^2*(s+w)^2) =
      6*(t*(s+w)^2-s^2)^2 + 6*s^2*w*(2*s+w) := by ring

theorem plugInLoss (s w : ℝ) :
    6*s^2-12*s^2+6*(s+w)^2 = 12*s*w+6*w^2 := by ring

theorem coefficient (c : ℝ) : 3*2*(4*c)^2/8^2=3/2*c^2 := by ring

/-- Projection residual bound from best approximation, using an explicit admissible
predictor. Probabilistic inputs (its variance and inner product) remain analytic. -/
theorem residualGuard (s w E : ℝ) (hs : 0 < s) (hw : 0 ≤ w)
    (best : ∀ t : ℝ, E ≤ 6*s^2-12*t*s^2+6*t^2*(s+w)^2) :
    E / (6*s^2) ≤ 1 - s^2/(s+w)^2 := by
  have hx : 0 < s+w := by linarith
  have den : 0 < 6*s^2 := by positivity
  apply (div_le_iff₀ den).mpr
  apply le_trans (best (s^2/(s+w)^2))
  apply le_of_eq
  field_simp
  ring

#print axioms residualGuard
#print axioms decimation
#print axioms cochain
#print axioms fourthAlias
#print axioms polarizationBudget
#print axioms regression
#print axioms plugInLoss
#print axioms coefficient
end D06.SoftCurvature110
