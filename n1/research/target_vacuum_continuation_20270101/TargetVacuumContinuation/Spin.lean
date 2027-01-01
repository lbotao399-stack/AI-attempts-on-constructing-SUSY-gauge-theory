import TargetVacuumContinuation.Orientation

/-! The actual Gaussian ratios and the original division by the ordered mass integral. The parameter is true for the magnetic periodic integral. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ}

def ratio (p : Bool) (U : GaugeField N) : ℝ :=
  if p then (ratioP U).re else (gluinoIntegral (opposite N) U 0 0).re

def atom (p : Bool) (U : GaugeField N) : ℂ :=
  if p then berezin (gaussian (onSpin chargeConj * periodicOverlap U))
  else berezin (gaussian (onSpin chargeConj * overlap (opposite N) U) * 1)

theorem atom_eq (p : Bool) (U : GaugeField N) (h : Regular U) :
    atom p U = (ratio p U : ℂ) * massIntegral N := by
  cases p with
  | false =>
    have e := gluino_berezin (opposite N) U h 0
    rw [massless] at e
    simpa only [atom, ratio, Bool.false_eq_true, if_false, mul_one,
      Complex.conj_eq_iff_re.mp (gluino_real (opposite N) U h 0)] using e
  | true =>
    simpa only [atom, ratio, if_true, (ratioP_real U h).2] using orientation U h

theorem ratio_nonneg (p : Bool) (U : GaugeField N) (h : Regular U) : 0 ≤ ratio p U := by
  cases p
  · exact (Complex.le_def.mp (gluino_nonneg (opposite N) U h)).1
  · exact (ratioP_real U h).1

theorem ratio_cont (p : Bool) : ContinuousOn (ratio (N := N) p) {U | Regular U} := by
  cases p
  · exact Complex.continuous_re.comp_continuousOn (integral_continuous (opposite N) 0 0)
  · exact Complex.continuous_re.comp_continuousOn ratioP_cont

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.ratio
#print axioms TargetVacuumContinuation.atom
#print axioms TargetVacuumContinuation.atom_eq
#print axioms TargetVacuumContinuation.ratio_nonneg
#print axioms TargetVacuumContinuation.ratio_cont
