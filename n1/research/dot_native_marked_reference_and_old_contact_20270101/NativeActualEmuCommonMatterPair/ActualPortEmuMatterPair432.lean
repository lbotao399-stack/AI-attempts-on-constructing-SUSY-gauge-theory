import YM.CF.Matter.Pair
import ActualPortGrassmannCongruence432
/-! Actual SU(2) symmetric-square matter contraction, for the common
Wilson-dressed color source on one endpoint. This is exact only for
the same transporter on both legs (the independently chosen paths
are not silently identified). -/
namespace Paper
open YM YM.CF YM.CF.SU YM.CF.Fock Matrix Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 700000

theorem actualPortEmuFullPairInvariant432(g:E)(u:Ket Aux):
    (matter g).val*Pair.fullM u*(matter g).valᵀ=Pair.fullM u:=by
  rw [←Pair.full_cong]
  rfl

theorem actualPortEmuFullPairReal432(u:Ket Aux):cc (Pair.fullM u)=Pair.fullM u:=by
  have h:cc Pair.pairing=Pair.pairing:=by rw [cc,Pair.pairing_star,Pair.pairing_trans]
  change cc ((1:Op (Fin 1))⊗ₖ Pair.pairing)= (1:Op (Fin 1))⊗ₖ Pair.pairing
  rw [op_cc_kron,cc_one,h]

theorem actualPortEmuFullPairConjugateInvariant432(g:E)(u:Ket Aux):
    cc (matter g).val*Pair.fullM u*(cc (matter g).val)ᵀ=Pair.fullM u:=by
  have h:=congrArg cc (actualPortEmuFullPairInvariant432 g u)
  have ht:cc ((matter g).valᵀ)=(cc (matter g).val)ᵀ:=by ext i j; rfl
  rw [cc_mul,cc_mul,actualPortEmuFullPairReal432,ht] at h
  exact h

theorem actualPortEmuColorCoeff432(M F:Op Slot)(h:M*F*Mᵀ=F)(i j:Slot):
    ∑ a,∑ b,M i a * F a b * M j b=F i j:=by
  have h0:=congrArg (fun A:Op Slot=>A i j) h
  simp only [Matrix.mul_apply,Matrix.transpose_apply,sum_mul] at h0
  rw [sum_comm] at h0
  exact h0

theorem actualPortEmuMatterColorCoeff432(g:E)(u:Ket Aux)(i j:Slot):
    ∑ a,∑ b,(matter g).val i a * Pair.fullM u a b * (matter g).val j b=Pair.fullM u i j:=
  actualPortEmuColorCoeff432 _ _ (actualPortEmuFullPairInvariant432 g u) i j

theorem actualPortEmuMatterConjugateColorCoeff432(g:E)(u:Ket Aux)(i j:Slot):
    ∑ a,∑ b,star ((matter g).val i a) * Pair.fullM u a b * star ((matter g).val j b)=Pair.fullM u i j:=
  actualPortEmuColorCoeff432 _ _ (actualPortEmuFullPairConjugateInvariant432 g u) i j

end
end Paper
#print axioms Paper.actualPortEmuFullPairInvariant432
#print axioms Paper.actualPortEmuFullPairReal432
#print axioms Paper.actualPortEmuFullPairConjugateInvariant432
#print axioms Paper.actualPortEmuColorCoeff432
#print axioms Paper.actualPortEmuMatterColorCoeff432
#print axioms Paper.actualPortEmuMatterConjugateColorCoeff432
