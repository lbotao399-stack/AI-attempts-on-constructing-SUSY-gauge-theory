import BoundaryWords.ContactCost

/-! Dimension two estimates for the actual SU(2) matrices, in the one-particle operator norm. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open TwistedVacuum PairedWords ThermalWords
variable {n k r : ℕ} {P Q : Obs n} {m : ℝ}
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01
variable [NeZero n] {x y : Site n} {U : Config n} {a : ℝ}

theorem unitFund (u : SU2) : ‖fundamental u‖ = 1 :=
  XuGap.ActualU1MatrixSpectralU01.unitary_norm _ (fund_unitaryL u)

theorem unitColor (b : Fin 3) : ‖colorBasis b‖ = 1 := by
  apply XuGap.ActualU1MatrixSpectralU01.unitary_norm
  rw [colorBasis_skew]
  fin_cases b <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [colorBasis,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

theorem trace_two (M : Mat2) : |traceReal M| ≤ 2 * ‖M‖ := by
  apply (Complex.abs_re_le_norm (Matrix.trace M)).trans
  rw [Matrix.trace,Fin.sum_univ_two]
  exact (norm_add_le _ _).trans ((add_le_add (entry_bound M 0 0)
    (entry_bound M 1 1)).trans_eq (two_mul _).symm)

theorem adjoint_entry (u : SU2) (a b : Fin 3) : ‖(adjColor u a b : ℂ)‖ ≤ 1 := by
  have f := unitFund u
  have r : ‖colorBasis a * fundamental u‖ ≤ 1 := by
    apply (norm_mul_le _ _).trans
    rw [unitColor,f,mul_one]
  have t : ‖colorBasis a * fundamental u * colorBasis b‖ ≤ 1 := by
    apply (norm_mul_le _ _).trans
    rwa [unitColor,mul_one]
  have g : ‖colorBasis a * fundamental u * colorBasis b * star (fundamental u)‖ ≤ 1 := by
    apply (norm_mul_le _ _).trans
    rwa [norm_star,f,mul_one]
  rw [Complex.norm_real,Real.norm_eq_abs,adjColor,abs_mul,abs_neg,abs_of_pos (by norm_num)]
  linarith [trace_two (colorBasis a * fundamental u * colorBasis b * star (fundamental u))]

#print axioms BoundaryWords.unitFund
#print axioms BoundaryWords.unitColor
#print axioms BoundaryWords.trace_two
#print axioms BoundaryWords.adjoint_entry

end BoundaryWords
end
