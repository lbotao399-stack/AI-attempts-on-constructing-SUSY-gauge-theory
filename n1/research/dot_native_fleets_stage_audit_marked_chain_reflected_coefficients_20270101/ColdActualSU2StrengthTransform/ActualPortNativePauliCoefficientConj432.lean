import ActualPortNativePauliCoefficientReflection432
/-! Exact same physical Pauli coefficient under native SU2 adjoint
conjugation, now for arbitrary group elements and not only closed
raw square at a matter node. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.Lattice Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 500000

theorem actualPortNativePauliCoefficientConj432 (q g:YM.CF.SU.E)(a:Fin 3):
    actualPortNativePauliCoefficient432 (q*g*q⁻¹) a=
      ∑b:Fin 3,actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 q) a b *
        actualPortNativePauliCoefficient432 g b:=by
  let M:=YM.CF.SU.fund g
  unfold actualPortNativePauliCoefficient432
  rw [YM.CF.SU.fund_mul,YM.CF.SU.fund_mul,YM.CF.SU.fund_inv]
  change trace (actualPortTargetPauli432 a*(YM.CF.SU.fund q*M*star (YM.CF.SU.fund q)))/(2*Complex.I)=_
  have hs:star (YM.CF.SU.fund q)*actualPortTargetPauli432 a*YM.CF.SU.fund q=
    ∑ b:Fin 3,actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 q) a b • actualPortTargetPauli432 b:=by
    have h:=actualPortAdjointSpec432 (actualPortSU2MatrixEquiv432 q⁻¹) a
    simp only [actualPortSU2MatrixValue432,YM.CF.SU.fund_inv,star_star,actualPortAdjointInvTranspose432] at h
    exact h.symm
  have ht:trace (actualPortTargetPauli432 a*(YM.CF.SU.fund q*M*star (YM.CF.SU.fund q)))=
      trace ((star (YM.CF.SU.fund q)*actualPortTargetPauli432 a*YM.CF.SU.fund q)*M):=by
    rw [show actualPortTargetPauli432 a*(YM.CF.SU.fund q*M*star (YM.CF.SU.fund q))=
      (actualPortTargetPauli432 a*YM.CF.SU.fund q*M)*star (YM.CF.SU.fund q) by simp only [mul_assoc],
      trace_mul_comm];simp only [mul_assoc]
  rw [ht,hs,Finset.sum_mul,Matrix.trace_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  exact mul_div_assoc ..
end
end Paper
#print axioms Paper.actualPortNativePauliCoefficientConj432
