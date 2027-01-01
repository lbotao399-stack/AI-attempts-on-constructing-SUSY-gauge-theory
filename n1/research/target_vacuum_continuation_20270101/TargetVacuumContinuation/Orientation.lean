import TargetVacuumContinuation.Regular

/-! The Pauli pairing is fixed at the outset. Both finite densities use the same reference integral. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
variable {N : ℕ+}

def ratioP (U : GaugeField N) : ℂ :=
  pfaffian (pairs N) (onSpin chargeConj * periodicOverlap U) /
    pfaffian (pairs N) (onSpin chargeConj)

theorem ratioP_cont : ContinuousOn (ratioP (N := N)) {U | Regular U} :=
  ((pfaffian_continuous (pairs N)).comp_continuousOn
    (continuousOn_const.mul overlap_cont)).div_const _

theorem periodic_normal (U : GaugeField N) (h : Regular U) :
    IsStarNormal (periodicOverlap U) := by
  obtain ⟨V,a,b,e⟩ := periodic_form U h
  rw [e]
  constructor
  change star _ * _ = _ * star _
  simp only [star_smul, star_add, star_one, star_trivial, smul_mul_assoc, mul_smul_comm,
    mul_add, add_mul, one_mul, mul_one, a, b]
  module

theorem orientation (U : GaugeField N) (h : Regular U) :
    berezin (gaussian (onSpin chargeConj * periodicOverlap U)) =
      ratioP U * massIntegral N := by
  rw [ratioP, div_mul_eq_mul_div, eq_div_iff charge_ne]
  exact gaussian_pfaffian (pairs N) (onSpin chargeConj) (periodicOverlap U)
    (periodic_normal U h) (periodicOverlap_transpose U h)

theorem ratioP_real (U : GaugeField N) (h : Regular U) :
    0 ≤ (ratioP U).re ∧ ((ratioP U).re : ℂ) = ratioP U := by
  obtain ⟨r,hr,eq⟩ := gaussian_nonneg_factor _ (periodic_form U h)
    (periodicOverlap_transpose U h) (periodicOverlap_conj U h)
  have k : ratioP U = (r : ℂ) := mul_right_cancel₀ mass_ne ((orientation U h).symm.trans eq)
  simp only [k, Complex.ofReal_re, hr, and_self]

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.ratioP
#print axioms TargetVacuumContinuation.ratioP_cont
#print axioms TargetVacuumContinuation.periodic_normal
#print axioms TargetVacuumContinuation.orientation
#print axioms TargetVacuumContinuation.ratioP_real
