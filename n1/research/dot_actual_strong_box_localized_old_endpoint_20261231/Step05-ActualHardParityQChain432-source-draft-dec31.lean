import Step05ActualHardParityQE432

/-! Literal hard Q cochain map from exact two-parity telescoping,
including the physical stored seam phase. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualHardToggleInvolutive432 (a:Fin 4)(ε:HardResidue):
    hardToggle (hardToggle ε a) a=ε:=by
  funext i
  by_cases hi:i=a
  · subst i
    unfold hardToggle
    simp only [Function.update_self]
    fin_cases h:ε a <;> simp [h]
  · simp [hardToggle,Function.update_noteq hi]

theorem actualHardTogglePreservesTransverse432 (I:Finset(Fin 4))(a:Fin 4)(ha:a∈I)(ε:HardResidue):
    (∀i:Fin 4,i∉I→hardToggle ε a i=0)↔∀i:Fin 4,i∉I→ε i=0:=by
  constructor <;> intro h i hi
  · have hh:=h i hi
    have hia:i≠a:=fun e=>hi (e.symm ▸ ha)
    simpa [hardToggle,Function.update_noteq hia] using hh
  · have hia:i≠a:=fun e=>hi (e.symm ▸ ha)
    simpa [hardToggle,Function.update_noteq hia] using h i hi

theorem actualHardDeltaTileSum432 (I:Finset(Fin 4))(a:Fin 4)(ha:a∈I)
    (p:HistMomentum)(η:HardResidue):
    ∑ε:HardResidue,if (∀i:Fin 4,i∉I→ε i=0) then hardDelta p a ε η else 0=
      if (∀i:Fin 4,i∉I.erase a→η i=0) then histQ p a else 0:=by
  classical
  let ok:HardResidue→Prop:=fun ε=>∀i:Fin 4,i∉I→ε i=0
  let plus:HardResidue→ℂ:=fun ε=>if η=hardToggle ε a then
    if ε a=0 then 1 else Complex.exp (Complex.I*p a) else 0
  let minus:HardResidue→ℂ:=fun ε=>if η=ε then 1 else 0
  have hsum: (∑ε:HardResidue,if ok ε then hardDelta p a ε η else 0)=
      (∑ε:HardResidue,if ok ε then plus ε else 0)-
        (∑ε:HardResidue,if ok ε then minus ε else 0):=by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ε _
    by_cases he:ok ε <;> simp [he,hardDelta,plus,minus]
  change _=_
  rw [hsum]
  have hp: (∑ε:HardResidue,if ok ε then plus ε else 0)=
      if ok η then (if η a=0 then Complex.exp (Complex.I*p a) else 1) else 0:=by
    rw [Finset.sum_eq_single (hardToggle η a)]
    · rw [show ok (hardToggle η a)↔ok η from actualHardTogglePreservesTransverse432 I a ha η]
      simp only [plus,actualHardToggleInvolutive432,if_pos rfl,hardToggle,Function.update_self]
      fin_cases h:η a <;> simp [h]
    · intro ε _ hne
      have hn:η≠hardToggle ε a:=by
        intro he
        have hh:=congrArg (fun w=>hardToggle w a) he
        rw [actualHardToggleInvolutive432] at hh
        exact hne hh.symm
      simp [plus,hn]
    · simp
  have hm:(∑ε:HardResidue,if ok ε then minus ε else 0)=if ok η then 1 else 0:=by
    rw [Finset.sum_eq_single η]
    · simp [minus]
    · intro ε _ hne;simp [minus,Ne.symm hne]
    · simp
  rw [hp,hm]
  have hlegal:(∀i:Fin 4,i∉I.erase a→η i=0)↔ok η ∧ η a=0:=by
    constructor
    · intro h
      refine ⟨?_,h a (Finset.notMem_erase _ _)⟩
      intro i hi;exact h i (fun hh=>hi (Finset.mem_erase.mp hh).2)
    · intro h i hi
      by_cases he:i=a
      · subst i;exact h.2
      · apply h.1 i
        intro hh;exact hi (Finset.mem_erase.mpr ⟨he,hh⟩)
  rw [hlegal]
  by_cases ho:ok η <;> by_cases hη:η a=0 <;> simp [ho,hη,histQ]

theorem actualHardQFaceChain432 (r:ℕ)(p:HistMomentum):
    hardQFace (r+1)*hardFineDnext r p=histDnext r p*hardQFace r:=by
  classical
  ext I f
  rcases f with ⟨η,J⟩
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  let ok:HardResidue→Prop:=fun ε=>∀i:Fin 4,i∉I.val→ε i=0
  have hl:(∑ε:HardResidue,∑K:HistFace(r+1),
      hardQFace (r+1) I (ε,K)*hardFineDnext r p (ε,K) (η,J))=
      ∑ε:HardResidue,if ok ε then hardFineDnext r p (ε,I) (η,J) else 0:=by
    apply Finset.sum_congr rfl
    intro ε _
    rw [Finset.sum_eq_single I]
    · by_cases h:ok ε <;> simp [hardQFace,ok,h]
    · intro K _ hK;simp [hardQFace,hK,Ne.symm hK]
    · simp
  rw [hl]
  rw [Finset.sum_eq_single J]
  · change _=histDnext r p I J*hardQFace r J (η,J)
    unfold hardFineDnext histDnext hardQFace
    have heq (ε:HardResidue):
        (if ok ε then ∑a∈I.val,if I.val.erase a=J.val then
        (-1:ℂ)^((I.val.filter (fun b=>b<a)).card)*hardDelta p a ε η else 0 else 0)=
        ∑a∈I.val,if I.val.erase a=J.val then
        (-1:ℂ)^((I.val.filter (fun b=>b<a)).card)*(if ok ε then hardDelta p a ε η else 0) else 0:=by
      by_cases h:ok ε <;> simp [h]
    simp_rw [heq]
    rw [Finset.sum_comm,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases haj:I.val.erase a=J.val
    · simp_rw [haj,if_true]
      rw [←Finset.mul_sum,show (∑ε:HardResidue,if ok ε then hardDelta p a ε η else 0)=
        if (∀i:Fin 4,i∉I.val.erase a→η i=0) then histQ p a else 0 from
          actualHardDeltaTileSum432 I.val a ha p η,haj]
      by_cases hq:∀i:Fin 4,i∉J.val→η i=0 <;> simp [hq]
    · simp [haj]
  · intro K _ hK
    simp [hardQFace,hK]
  · simp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardQFaceChain432
