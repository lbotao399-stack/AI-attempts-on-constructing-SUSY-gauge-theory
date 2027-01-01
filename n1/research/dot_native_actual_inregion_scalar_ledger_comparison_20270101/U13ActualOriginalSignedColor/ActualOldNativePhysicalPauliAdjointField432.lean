import ActualOldNativePhysicalPauliColorGauge432
/-! Covariance of the exact physical adjoint transporter under the
same old Pauli half-turn; applies to signed inverse columns and
canonical Fourier contour path coefficients. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 2500000
theorem actualOldNativePhysicalPauliAdjInverse432(a c d:Fin 3):
    adjColor ((actualOldNativePhysicalPauliHalfTurn432 a)⁻¹) c d=
      if c=d then actualOldNativePhysicalPauliSign432 a c else 0:=by
  have h:=congrArg (fun M:Mat3=>M c d) (adjoint_inverse (actualOldNativePhysicalPauliHalfTurn432 a))
  change (adjColor ((actualOldNativePhysicalPauliHalfTurn432 a)⁻¹) c d:ℂ)=
    star (adjColor (actualOldNativePhysicalPauliHalfTurn432 a) d c:ℂ) at h
  rw [actualOldNativePhysicalPauliHalfTurnAdj432] at h
  have hh:=congrArg Complex.re h
  by_cases he:c=d
  · subst d
    simpa [actualOldNativePhysicalPauliSign432] using hh
  · simpa [he,Ne.symm he] using hh
theorem actualOldNativePhysicalPauliAdjointConj432(a c d:Fin 3)(U:SU2):
    let g:=actualOldNativePhysicalPauliHalfTurn432 a
    adjColor (g*U*g⁻¹) c d=
      actualOldNativePhysicalPauliSign432 a c*actualOldNativePhysicalPauliSign432 a d*adjColor U c d:=by
  dsimp only
  let g:=actualOldNativePhysicalPauliHalfTurn432 a
  have h:=congrArg (fun A:Mat3=>A c d) (show adMatrix (g*U*g⁻¹)=adMatrix g*adMatrix U*adMatrix g⁻¹ by rw [adjoint_mul,adjoint_mul])
  have h' := congrArg Complex.re h
  change adjColor (g*U*g⁻¹) c d= (_) at h'
  simp only [Matrix.mul_apply,adMatrix] at h'
  simp_rw [g,actualOldNativePhysicalPauliHalfTurnAdj432,actualOldNativePhysicalPauliAdjInverse432] at h'
  simp [ite_mul,mul_ite,eq_comm,actualOldNativePhysicalPauliSign432,Complex.ofReal_mul,Complex.ofReal_re] at h' ⊢
  linear_combination h'
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliAdjInverse432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliAdjointConj432
