import ActualPortTargetCutCharge432
/-! Literal physical target packed mass data. The same actual lower
cut and spinJ are supported, real, square -1, and preserve the actual
charge quadratic. No gauge- or field-dependent choice. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Fock YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 850000
variable (N:Side)[LinearOrder (Tx N (Fin 3))]
theorem actualPortTargetPackedMassData432:
    let J:Op (Tx N (Fin 3)):=spin N (Fin 3) spinJ
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    Even (Fintype.card (Tx N (Fin 3)))∧cc J=J∧J*J= -1∧
      (∀i j,¬(i∈actualPortTargetLowerCut432 N↔j∈actualPortTargetLowerCut432 N)→J i j=0)∧
      Jᵀ*C*J=C∧cc C=C:=by
  intro J C
  obtain ⟨hr,hsk,hJ⟩:=actualPortTargetSpinJRealityOnly432 N
  have he:Even (Fintype.card (Tx N (Fin 3))):=by
    refine ⟨6*Fintype.card (Site N),?_⟩
    change Fintype.card (Site N×SpinIdx×Fin 3)=_
    rw [Fintype.card_prod,Fintype.card_prod]
    norm_num [SpinIdx]
    omega
  have hCr:cc C=C:=by
    unfold C
    ext ⟨x,b,c⟩ ⟨y,d,e⟩
    by_cases h:x=y
    · subst y
      fin_cases b <;> fin_cases d <;> by_cases hce:c=e <;> simp [spin,jump_apply,actualPortTargetChargeLight432,cc,Matrix.one_apply,hce]
    · simp [spin,jump_apply,cc,h]
  refine ⟨he,hr,hJ,actualPortTargetPhysicalSpinJCross432 N,?_,hCr⟩
  let B:=cutM (actualPortTargetLowerCut432 N)ᶜ
  let G:=B-(1-B)
  have hB:Commute B J:=actualPortTargetPhysicalCutCommute432 N
  have hG:G*J=J*G:=by
    unfold G
    rw [sub_mul,sub_mul,mul_sub,mul_sub,one_mul,mul_one,hB.eq]
  have hC:J*G=C:=by
    unfold G B J C
    have h:=(actualPortTargetCutCharge432 N).1
    rw [actualPortTargetCutDecEq432 N] at h
    exact h
  rw [←hC,hsk,neg_mul,neg_mul]
  calc
    _= -(J*(J*(G*J))):=by noncomm_ring
    _= -(J*(J*(J*G))):=by rw [hG]
    _= -((J*J)*(J*G)):=by noncomm_ring
    _=_:=by rw [hJ,neg_mul,one_mul,neg_neg]
end
end Paper
#print axioms Paper.actualPortTargetPackedMassData432
