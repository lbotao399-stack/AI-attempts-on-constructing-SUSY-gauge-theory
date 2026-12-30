Pinned Lean 4.32, trust zero warningsAsError, checked both declarations with standard three axioms; compiled olean. Exact inequality constants 60 and 52 from actual author GluinoGap.difference_bound. Receiver assumes actual geometric and matrix inequalities, not proving native comparison itself. Native seam frame and global Cells sweep proof attempts timed out, neither asserted. Exact source and log:
4c1e62232e8054a4e076e202fa0c92d53c38c49ad4d694b8314e06ccb029f1fa  t06-uv20/donor/Step08UnsignedGapReceiver.lean
94190c0bd2fe4ef6bbfc4147c320decf0ceadfb296c2342f9eed1d6899f55fda  t06-uv20/donor/Step08UnsignedGapReceiver.olean
285b55496eeec7935f74df618d310299f016d9e8c20c8a2b8650e3ebb601a58a  t06-uv20/donor/step08-unsigned-gap-receiver-replay.log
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
'Paper.unsigned_corner_absorption' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.unsigned_gluino_gap_from_actual_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
