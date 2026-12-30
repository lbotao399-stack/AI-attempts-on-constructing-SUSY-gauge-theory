import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace Paper
/-- Absorb the centered-to-corner unsigned transport discrepancy, with the actual
row normalization included in the Poincare constant. -/
theorem unsigned_corner_absorption (X d Qcorner Qactual A E : ℝ)
    (hX : 0 ≤ X) (hd : 0 ≤ d) (_hQa : 0 ≤ Qactual) (hA : 0 ≤ A)
    (hp : X ≤ A*(d+Qcorner)) (hc : Qcorner ≤ 2*Qactual+2*E^2*X)
    (he : 2*A*E^2 ≤ 1/2) :
    X ≤ 4*A*(d+Qactual) := by
  have h1 := hp.trans (mul_le_mul_of_nonneg_left (add_le_add_right hc d) hA)
  have h2 := mul_le_mul_of_nonneg_right he hX
  nlinarith [mul_nonneg hA hd]

/-- Use the literal overlap real-part relation and GluinoGap difference bound:
the coarse row here can be unsigned, regardless of the AP cut. -/
theorem unsigned_gluino_gap_from_actual_estimates
    (X D d Q A e : ℝ) (hX : 0 ≤ X) (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (hA : 0 ≤ A) (hp : X ≤ A*(d+Q))
    (hd : d ≤ 60*e*X+52*Real.sqrt D*Real.sqrt X)
    (he : 60*e*A ≤ 1/4) :
    X ≤ 4*(A+(52*A)^2)*(D+Q) := by
  have h1 := hp.trans (mul_le_mul_of_nonneg_left (add_le_add_left hd Q) hA)
  have h2 := mul_le_mul_of_nonneg_right he hX
  have h3 := sq_nonneg (Real.sqrt X / 2 - 52*A*Real.sqrt D)
  have hx := Real.sq_sqrt hX
  have hz := Real.sq_sqrt hD
  have hz2 := congrArg (fun q : ℝ => (52*A)^2*q) hz
  have h4 : 52*A*Real.sqrt D*Real.sqrt X ≤ X/4+(52*A)^2*D := by
    nlinarith
  have h5 : X ≤ 2*((52*A)^2*D+A*Q) := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg (52*A)) hQ, mul_nonneg hA hD,
    mul_nonneg (sq_nonneg (52*A)) hD,mul_nonneg hA hQ]

#print axioms unsigned_corner_absorption
#print axioms unsigned_gluino_gap_from_actual_estimates
end Paper
