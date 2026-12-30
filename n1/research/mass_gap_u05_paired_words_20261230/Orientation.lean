import TwistedVacuum.PairChange

/-! The adjoint of the stored SU(2) fundamental preserves the three-color orientation. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}

def pauliColumn (M : Mat3) (j : Fin 3) : Mat2 :=
  ∑ i, M i j • colorBasis i

theorem triple_trace (M : Mat3) :
    Matrix.trace (pauliColumn M 0 * pauliColumn M 1 * pauliColumn M 2) = 2 * M.det := by
  rw [Matrix.det_fin_three]
  norm_num [pauliColumn,Fin.sum_univ_three,Matrix.trace,Fin.sum_univ_two,Matrix.mul_apply,
    Matrix.smul_apply,smul_eq_mul,colorBasis_zero,colorBasis_one,colorBasis_two]
  ring_nf
  have h : Complex.I ^ 3 = -Complex.I := by rw [pow_succ,Complex.I_sq,neg_one_mul]
  simp only [h,Complex.I_sq]
  ring

theorem pauli_action (g : SU2) (i : Fin 3) :
    pauliColumn (adMatrix g) i = fundamental g * colorBasis i * star (fundamental g) :=
  (adjoint_expand g i).symm

theorem triple_fixed (g : SU2) (A B C : Mat2) :
    Matrix.trace ((fundamental g * A * star (fundamental g)) *
      (fundamental g * B * star (fundamental g)) *
      (fundamental g * C * star (fundamental g))) = Matrix.trace (A * B * C) := by
  let V := fundamental g
  have h : star V * V = 1 := fund_unitaryL g
  have t (X : Mat2) : star V * (V * X) = X := by rw [← mul_assoc,h,one_mul]
  change Matrix.trace (V * A * star V * (V * B * star V) * (V * C * star V)) = _
  simp only [mul_assoc,t]
  rw [Matrix.trace_mul_comm]
  simp only [← mul_assoc]
  rw [mul_assoc _ (star V),h,mul_one]

theorem det_ad (g : SU2) : (adMatrix g).det = 1 := by
  have h := triple_trace (adMatrix g)
  rw [pauli_action,pauli_action,pauli_action,triple_fixed] at h
  have e : Matrix.trace (colorBasis 0 * colorBasis 1 * colorBasis 2) = 2 := by
    rw [colorBasis_zero,colorBasis_one,colorBasis_two]
    norm_num [Matrix.trace,Fin.sum_univ_two,Matrix.mul_apply]
  rw [e] at h
  linear_combination - h / 2

#print axioms PairedWords.pauliColumn
#print axioms PairedWords.triple_trace
#print axioms PairedWords.pauli_action
#print axioms PairedWords.triple_fixed
#print axioms PairedWords.det_ad

end PairedWords
end
