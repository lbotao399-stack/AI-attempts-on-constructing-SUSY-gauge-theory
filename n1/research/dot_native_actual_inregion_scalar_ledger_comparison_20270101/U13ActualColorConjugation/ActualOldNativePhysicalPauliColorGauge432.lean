import ActualOldNativePhysicalPauliRotations432
import XuGap.ActualU1AdjointAlgebraU01
/-! Exact color tangent and color extraction under the same original
physical SU(2) half-turn. Uses the original i-Pauli adjoint expansion,
not a separately postulated sign representation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000
def actualOldNativePhysicalPauliSign432(a c:Fin 3):ℝ:=if a=c then 1 else -1
theorem actualOldNativePhysicalPauliSignSq432(a c:Fin 3):
    actualOldNativePhysicalPauliSign432 a c * actualOldNativePhysicalPauliSign432 a c=1:=by
  unfold actualOldNativePhysicalPauliSign432
  split <;> norm_num

theorem actualOldNativePhysicalPauliConjBasis432(a c:Fin 3):
    fundamental (actualOldNativePhysicalPauliHalfTurn432 a)*colorBasis c*
      fundamental ((actualOldNativePhysicalPauliHalfTurn432 a)⁻¹)=
        (actualOldNativePhysicalPauliSign432 a c:ℂ)•colorBasis c:=by
  rw [fund_inv,adjoint_expand]
  simp_rw [actualOldNativePhysicalPauliHalfTurnAdj432]
  simp [actualOldNativePhysicalPauliSign432,ite_smul,eq_comm]

theorem actualOldNativePhysicalPauliInvConjBasis432(a c:Fin 3):
    fundamental ((actualOldNativePhysicalPauliHalfTurn432 a)⁻¹)*colorBasis c*
      fundamental (actualOldNativePhysicalPauliHalfTurn432 a)=
        (actualOldNativePhysicalPauliSign432 a c:ℂ)•colorBasis c:=by
  have h:=actualOldNativePhysicalPauliConjBasis432 a c
  rw [fund_inv,actualOldNativePhysicalPauliHalfTurnFund432,colorBasis_skew] at h ⊢
  calc
    _=colorBasis a*colorBasis c*(-colorBasis a):=by noncomm_ring
    _=_:=h

theorem actualOldNativePhysicalPauliColorCoeff432(a c:Fin 3)(A:Mat2):
    colorCoeff (fundamental (actualOldNativePhysicalPauliHalfTurn432 a)*A*
      fundamental ((actualOldNativePhysicalPauliHalfTurn432 a)⁻¹)) c=
        actualOldNativePhysicalPauliSign432 a c*colorCoeff A c:=by
  let g:=actualOldNativePhysicalPauliHalfTurn432 a
  have ht:Matrix.trace (colorBasis c*(fundamental g*A*fundamental g⁻¹))=
    Matrix.trace ((fundamental g⁻¹*colorBasis c*fundamental g)*A):=by
    rw [show colorBasis c*(fundamental g*A*fundamental g⁻¹)=
      (colorBasis c*fundamental g*A)*fundamental g⁻¹ by noncomm_ring,Matrix.trace_mul_comm]
    congr 1
    noncomm_ring
  unfold colorCoeff traceReal
  change -(1/2:ℝ)*(Matrix.trace (colorBasis c*(fundamental g*A*fundamental g⁻¹))).re=_
  rw [ht,actualOldNativePhysicalPauliInvConjBasis432,smul_mul_assoc,Matrix.trace_smul]
  simp [Complex.mul_re]
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliSignSq432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliConjBasis432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliColorCoeff432
