import TargetMagneticSupport.Witness
import TargetVacuumContinuation.Strip

/-! A nonzero Berezin coefficient in exactly the normalization of the magnetic partition function. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open TargetVacuumContinuation
variable {N : ℕ+} {c : SU2 → ℝ}

theorem allowed (N : ℕ+) (hc : IsCutoff c) :
    0 < TargetVacuumContinuation.fixed true c (sample N) := by
  refine Finset.prod_pos fun ⟨x,i,j⟩ _ => ?_
  by_cases t : i < j
  · simp only [if_pos t,face,if_true,sample,corner x t]
    exact hc.one
  simp only [if_neg t,one_pos]

theorem nonsingular (U : GaugeField N) (r : Regular U)
    (j : (periodicOverlap U).det ≠ 0) :
    berezin (gaussian (onSpin chargeConj * periodicOverlap U)) ≠ 0 := by
  have k : IsUnit (onSpin chargeConj * periodicOverlap U).det := by
    rw [Matrix.det_mul]
    exact (field_unit (N := N)).mul (isUnit_iff_ne_zero.mpr j)
  have e := periodicOverlap_transpose U r
  have l : (onSpin chargeConj * periodicOverlap U)ᵀ = -(onSpin chargeConj * periodicOverlap U) := by
    rw [Matrix.transpose_mul,charge_transpose,mul_neg,e]
  exact (gaussian_both k l).2

theorem ratio_pos (N : ℕ+) (hc : IsCutoff c) :
    0 < ratio true (fermionLinks (sample N)) := by
  have r := regular true hc (allowed N hc).ne'
  refine (ratio_nonneg true _ r).lt_of_ne ?_
  intro a
  have t := atom_eq true _ r
  rw [← a,Complex.ofReal_zero,zero_mul] at t
  exact nonsingular _ r (full_rank N) t

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.allowed
#print axioms TargetMagneticSupport.nonsingular
#print axioms TargetMagneticSupport.ratio_pos
