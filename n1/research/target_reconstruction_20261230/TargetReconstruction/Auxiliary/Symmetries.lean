import TargetReconstruction.Statements.AuxiliarySplit
import Paper.Symmetry

namespace TargetReconstruction.Step05
open Matrix Paper

namespace Symmetries
variable {N : ℕ+}

/-- A spin matrix commutes with the sign at each site. -/
lemma spin_rowSign (S : Matrix (Fin 4) (Fin 4) ℂ) :
    onSpin S * rowSign N = rowSign N * onSpin S := by
  apply Matrix.ext
  intro p q
  rw [rowSign, mul_diagonal, diagonal_mul]
  by_cases h : p.1 = q.1
  · rw [h, mul_comm]
  · simp [onSpin, h]

/-- The two chirality factors cancel after moving the row signs outside. -/
lemma moved_eq (U : GaugeField N) :
    onSpin chargeConj * (onSpin gammaFive * movedWilson U) =
      rowSign N * (onSpin chargeConj * wilson (seam N) U) * rowSign N := by
  unfold movedWilson hermitianWilson
  simp only [mul_assoc]
  rw [← mul_assoc (onSpin gammaFive) (rowSign N), spin_rowSign, mul_assoc,
    ← mul_assoc (onSpin gammaFive) (onSpin gammaFive), spin_mul, five_sq, spin_one,
    one_mul, ← mul_assoc (onSpin chargeConj) (rowSign N), spin_rowSign, mul_assoc]

/-- Charge conjugation makes the Wilson operator skew-symmetric. -/
lemma charge_wilson_skew (cut : Lattice N) (U : GaugeField N) :
    (onSpin chargeConj * wilson cut U)ᵀ = -(onSpin chargeConj * wilson cut U) := by
  rw [transpose_mul, spin_transpose, charge_skew, spin_neg, mul_neg, wilson_transpose]

end Symmetries

theorem symmetries : Symmetries := by
  intro N U
  constructor
  · rw [← hermitian_is]
    exact (YM.CF.Lat.frame adjointHom U (seam N)).selfadjoint.star_eq
  · rw [Symmetries.moved_eq, transpose_mul, transpose_mul, Symmetries.charge_wilson_skew]
    simp only [rowSign, diagonal_transpose, neg_mul, mul_neg, mul_assoc]


end TargetReconstruction.Step05
