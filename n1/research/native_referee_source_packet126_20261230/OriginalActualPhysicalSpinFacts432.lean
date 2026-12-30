import OriginalActualPhysicalPairedMassPf432

namespace ActualU08RosterHeightCap432
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {n:ℕ}

def spinPartnerIndex (i:Fin 4):Fin 4:= ![1,0,3,2] i
def spinPartnerSign (i:Fin 4):ℂ:= ![1,-1,1,-1] i
def spinWeylSign (i:Fin 4):ℂ:= ![1,1,-1,-1] i
def partnerSlot (x:Slot n):Slot n:=(x.1,spinPartnerIndex x.2.1,x.2.2)

theorem partnerSlot_twice (x:Slot n):partnerSlot (partnerSlot x)=x:=by
  rcases x with ⟨x,i,c⟩
  fin_cases i <;> rfl

theorem spinPartnerSign_flip (i:Fin 4):spinPartnerSign (spinPartnerIndex i)= -spinPartnerSign i:=by
  fin_cases i <;> norm_num [spinPartnerIndex,spinPartnerSign] <;> rfl

theorem spinPartnerSign_square (i:Fin 4):spinPartnerSign i*spinPartnerSign i=1:=by
  fin_cases i <;> norm_num [spinPartnerSign]

theorem spinWeylSign_flip (i:Fin 4):spinWeylSign (spinPartnerIndex i)=spinWeylSign i:=by
  fin_cases i <;> rfl

theorem spinWeylSign_square (i:Fin 4):spinWeylSign i*spinWeylSign i=1:=by
  fin_cases i <;> norm_num [spinWeylSign]

/-- Exact sparse physical matrices from original U01 definition. No
coordinate permutation or sign of the original ordered spin basis changes. -/
theorem actualJ_apply (x y:Slot n):
    (liftSpin spinJ:Op n) x y=if y=partnerSlot x then spinPartnerSign x.2.1 else 0:=by
  rcases x with ⟨x,a,c⟩
  rcases y with ⟨y,b,d⟩
  fin_cases a <;> fin_cases b <;>
    simp [liftSpin,spinJ,partnerSlot,spinPartnerIndex,spinPartnerSign,Prod.ext_iff,eq_comm,and_assoc]

theorem actualChir_apply (x y:Slot n):
    (chir:Op n) x y=if x=y then spinWeylSign x.2.1 else 0:=by
  rcases x with ⟨x,a,c⟩
  rcases y with ⟨y,b,d⟩
  fin_cases a <;> fin_cases b <;>
    simp [chir,liftSpin,gradingSpin,spinWeylSign,Prod.ext_iff,eq_comm,and_assoc]

theorem actualCharge_apply (x y:Slot n):
    (charge:Op n) x y=if y=partnerSlot x then -spinPartnerSign x.2.1*spinWeylSign x.2.1 else 0:=by
  rcases x with ⟨x,a,c⟩
  rcases y with ⟨y,b,d⟩
  fin_cases a <;> fin_cases b <;>
    simp [charge,chargeSpin,liftSpin,spinJ,gradingSpin,Matrix.mul_apply,Fin.sum_univ_four,
      partnerSlot,spinPartnerIndex,spinPartnerSign,spinWeylSign,Prod.ext_iff,eq_comm,and_assoc]

theorem actualPhysicalJ_real:(liftSpin spinJ:Op n).map star=liftSpin spinJ:=by
  ext x y
  rw [Matrix.map_apply,actualJ_apply]
  split_ifs
  · rcases x with ⟨x,a,c⟩
    fin_cases a <;> norm_num [spinPartnerSign]
  · simp

theorem actualPhysicalChir_real:(chir:Op n).map star=chir:=by
  ext x y
  rw [Matrix.map_apply,actualChir_apply]
  split_ifs
  · rcases x with ⟨x,a,c⟩
    fin_cases a <;> norm_num [spinWeylSign]
  · simp

theorem actualPhysicalChir_hermitian:(chir:Op n)ᴴ=chir:=by
  change ((chir:Op n).map star)ᵀ=chir
  rw [actualPhysicalChir_real]
  ext x y
  change (chir:Op n) y x=(chir:Op n) x y
  rw [actualChir_apply,actualChir_apply]
  by_cases h:x=y
  · subst y
    simp
  · simp [h,Ne.symm h]

theorem actualPhysicalJ_transpose:(liftSpin spinJ:Op n)ᵀ= -(liftSpin spinJ:Op n):=by
  ext x y
  change (liftSpin spinJ:Op n) y x= - (liftSpin spinJ:Op n) x y
  rw [actualJ_apply,actualJ_apply]
  by_cases h:y=partnerSlot x
  · subst y
    rw [partnerSlot_twice]
    simp [partnerSlot,spinPartnerSign_flip]
  · have hn:x≠partnerSlot y:=fun hx=>h (by rw [hx,partnerSlot_twice])
    simp [h,hn]

theorem actualPhysicalJ_square:(liftSpin spinJ:Op n)*(liftSpin spinJ:Op n)= -1:=by
  classical
  ext x y
  rw [Matrix.mul_apply]
  simp only [actualJ_apply,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [partnerSlot_twice]
  by_cases h:y=x
  · subst y
    simp [partnerSlot,spinPartnerSign_flip,spinPartnerSign_square]
  · simp [h,Ne.symm h]

theorem actualPhysicalChir_square:(chir:Op n)*(chir:Op n)=1:=by
  classical
  ext x y
  rw [Matrix.mul_apply]
  simp only [actualChir_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  by_cases h:x=y
  · subst y
    simp [spinWeylSign_square]
  · simp [h]

theorem actualPhysicalJChir_commute:(liftSpin spinJ:Op n)*chir=chir*liftSpin spinJ:=by
  classical
  ext x y
  simp only [Matrix.mul_apply,actualJ_apply,actualChir_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true]
  by_cases h:y=partnerSlot x
  · subst y
    simp [partnerSlot,spinWeylSign_flip,mul_comm]
  · simp [h,Ne.symm h]

theorem actualPhysicalCharge_eq:(charge:Op n)= -(liftSpin spinJ:Op n)*chir:=by
  classical
  ext x y
  rw [Matrix.neg_mul]
  simp only [Matrix.neg_apply,Matrix.mul_apply,actualCharge_apply,actualJ_apply,actualChir_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  by_cases h:y=partnerSlot x
  · subst y
    simp [partnerSlot,spinWeylSign_flip]
  · simp [h,Ne.symm h]

theorem actualPhysicalCharge_inv:(charge:Op n)⁻¹=chir*liftSpin spinJ:=by
  apply Matrix.inv_eq_right_inv
  rw [actualPhysicalCharge_eq,Matrix.mul_assoc,←Matrix.mul_assoc (chir:Op n),
    actualPhysicalChir_square,Matrix.one_mul,Matrix.neg_mul,actualPhysicalJ_square,neg_neg]

end
end ActualU08RosterHeightCap432
#print axioms ActualU08RosterHeightCap432.actualPhysicalJ_real
#print axioms ActualU08RosterHeightCap432.actualPhysicalJ_square
#print axioms ActualU08RosterHeightCap432.actualPhysicalJ_transpose
#print axioms ActualU08RosterHeightCap432.actualPhysicalJChir_commute
#print axioms ActualU08RosterHeightCap432.actualPhysicalChir_hermitian
#print axioms ActualU08RosterHeightCap432.actualPhysicalCharge_inv
