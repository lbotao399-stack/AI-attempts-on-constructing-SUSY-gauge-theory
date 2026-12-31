import Step05ActualHardParityQChain432

/-! Literal hard E cochain map. The transverse interpolation
difference is q/2 on both actual parity halves. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualHardInterpFactor432 (p:HistMomentum)(I:Finset(Fin 4))(ε:HardResidue)(i:Fin 4):ℂ:=
  if i∈I ∨ ε i=0 then 1 else (1+Complex.exp (Complex.I*p i))/2

def actualHardInterpWeight432 (r:ℕ)(p:HistMomentum)(I:Finset(Fin 4))(ε:HardResidue):ℂ:=
  (2:ℂ)⁻¹^r*∏i:Fin 4,actualHardInterpFactor432 p I ε i

theorem actualHardDeltaInterpSum432 (r:ℕ)(p:HistMomentum)(I J:Finset(Fin 4))
    (a:Fin 4)(ha:a∈I)(hJ:I.erase a=J)(ε:HardResidue):
    (∑η:HardResidue,hardDelta p a ε η*actualHardInterpWeight432 r p J η)=
      histQ p a*actualHardInterpWeight432 (r+1) p I ε:=by
  classical
  let f:=actualHardInterpWeight432 r p J
  let g:=fun η i=>actualHardInterpFactor432 p J η i
  let R:=∏i∈(Finset.univ:Finset(Fin 4)).erase a,actualHardInterpFactor432 p I ε i
  have hsum:(∑η:HardResidue,hardDelta p a ε η*f η)=
      (if ε a=0 then 1 else Complex.exp (Complex.I*p a))*f (hardToggle ε a)-f ε:=by
    unfold hardDelta
    simp_rw [sub_mul,ite_mul,zero_mul]
    rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq',Finset.mem_univ,if_pos trivial,if_pos trivial,one_mul]
  have hnot:a∉J:=by rw [←hJ];exact Finset.notMem_erase _ _
  have hother (i:Fin 4)(hi:i≠a):i∈J↔i∈I:=by rw [←hJ,Finset.mem_erase];simp [hi]
  have hrest (η:HardResidue)(hη:∀i:Fin 4,i≠a→η i=ε i):
      (∏i∈(Finset.univ:Finset(Fin 4)).erase a,g η i)=R:=by
    apply Finset.prod_congr rfl
    intro i hi
    have hia: i≠a:=(Finset.mem_erase.mp hi).1
    simp [g,actualHardInterpFactor432,hother i hia,hη i hia]
  have hw (η:HardResidue)(hη:∀i:Fin 4,i≠a→η i=ε i):
      f η=(2:ℂ)⁻¹^r*g η a*R:=by
    unfold f actualHardInterpWeight432
    rw [←Finset.mul_prod_erase _ (Finset.mem_univ a)]
    rw [hrest η hη]
    ring
  have hWI:actualHardInterpWeight432 (r+1) p I ε=(2:ℂ)⁻¹^(r+1)*R:=by
    unfold actualHardInterpWeight432
    rw [←Finset.mul_prod_erase _ (Finset.mem_univ a)]
    simp [actualHardInterpFactor432,ha,R]
  rw [hsum,hw ε (fun _ _=>rfl),hw (hardToggle ε a)
    (fun i hi=>by simp [hardToggle,Function.update_noteq hi]),hWI]
  unfold g actualHardInterpFactor432 hardToggle
  simp only [hnot,false_or,Function.update_self]
  fin_cases h:ε a <;> simp [h,histQ,pow_succ] <;> ring

theorem actualHardEFaceChain432 (r:ℕ)(p:HistMomentum):
    hardFineDnext r p*hardEFace r p=hardEFace (r+1) p*histDnext r p:=by
  classical
  ext e J
  rcases e with ⟨ε,I⟩
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  have hl:(∑η:HardResidue,∑K:HistFace r,
      hardFineDnext r p (ε,I) (η,K)*hardEFace r p (η,K) J)=
      ∑η:HardResidue,hardFineDnext r p (ε,I) (η,J)*
        actualHardInterpWeight432 r p J.val η:=by
    apply Finset.sum_congr rfl
    intro η _
    rw [Finset.sum_eq_single J]
    · simp [hardEFace,actualHardInterpWeight432,actualHardInterpFactor432]
    · intro K _ hK;simp [hardEFace,hK]
    · simp
  rw [hl,Finset.sum_eq_single I]
  · unfold hardFineDnext histDnext
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hr:hardEFace (r+1) p (ε,I) I=actualHardInterpWeight432 (r+1) p I.val ε:=by
      simp [hardEFace,actualHardInterpWeight432,actualHardInterpFactor432]
    rw [hr,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hJ:I.val.erase a=J.val
    · simp_rw [hJ,if_true]
      have hh:=actualHardDeltaInterpSum432 r p I.val J.val a ha hJ ε
      calc
        _=(-1:ℂ)^((I.val.filter (fun b=>b<a)).card)*
          (∑η:HardResidue,hardDelta p a ε η*actualHardInterpWeight432 r p J.val η):=by
          rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro η _;ring
        _=_:=by rw [hh];ring
    · simp [hJ]
  · intro K _ hK;simp [hardEFace,hK,Ne.symm hK]
  · simp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardEFaceChain432
