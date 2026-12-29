import XuGap.ContinuumDomain
noncomputable section
open Set Filter Topology
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:UnitResolution H} (F:ContinuumFields S ι)
 (hDense:Dense (↑(F.generated.map S.smooth.subtype):Set H))
include hDense in
/-- A nonzero state in the actual odd grade and actual compact-word
cyclicity imply an actual nonzero odd compact smear. No independent
point-form nonzero premise or substitute odd state is needed. -/
theorem actualRNGeneratedOddWitness
    (hOdd:∃ v:H,v≠0∧F.grade.sign v= -v):
    ∃ (i:ι) (f:SpaceTest) (v:S.smooth),F.parity i=true∧HasCompactSupport (⇑f:Momentum→ℂ)∧
      (F.smear i f).act v≠0:=by
  by_contra! hn
  let K:=LinearMap.ker (F.grade.sign.toLinearMap-(1:Module.End ℂ H))
  have hK:∀ v:H,v∈K↔F.grade.sign v=v:=by
    intro v
    change F.grade.sign v-v=0 ↔ _
    exact sub_eq_zero
  have hw (l:List (F.fields univ)):F.grade.sign (F.word l)=F.word l:=by
    induction l with
    | nil=>exact F.evenVacuum
    | cons A l ih=>
      obtain ⟨i,f,hf,_,he⟩:=A.property
      change A.val=F.smear i f at he
      change F.grade.sign (A.val.act (F.word l))=(A.val.act (F.word l):H)
      rw [he]
      by_cases h:F.parity i=true
      · have hx:=hn i f (F.word l) h hf
        rw [hx,Submodule.coe_zero,map_zero]
      · have hF:F.parity i=false:=Bool.eq_false_of_not_eq_true h
        have hh:=F.odd_even i f (F.word l)
        have hCore:F.grade.core (F.word l)=F.word l:=Subtype.ext ih
        change ((F.smear i f).act (F.grade.core (F.word l)):H)=F.grade.output (F.parity i) ((F.smear i f).act (F.word l)) at hh
        rw [hCore,hF,Grading.output] at hh
        simp at hh
        exact hh.symm
  have hGen:∀ v∈F.generated,(v:H)∈K:=by
    intro v hv
    refine Submodule.span_induction (fun v hv=>?_ ) (by exact K.zero_mem)
      (fun x y _ _ hx hy=>K.add_mem hx hy) (fun c x _ hx=>K.smul_mem c hx) hv
    obtain ⟨l,rfl⟩:=hv
    exact (hK _).2 (hw l)
  have hClosed:IsClosed (K:Set H):=by
    rw [show (K:Set H)={v:H|F.grade.sign v=v} from Set.ext hK]
    exact isClosed_eq F.grade.sign.continuous continuous_id
  have hsub:(↑(F.generated.map S.smooth.subtype):Set H)⊆K:=by
    rintro _ ⟨u,hu,rfl⟩
    exact hGen u hu
  have hAll(v:H):v∈K:=closure_minimal hsub hClosed (hDense v)
  obtain ⟨v,hv,hodd⟩:=hOdd
  have he: F.grade.sign v=v:=(hK v).1 (hAll v)
  rw [hodd] at he
  have hz:(2:ℂ)•v=0:=by
    rw [two_smul]
    calc
      v+v=v+(-v):=congrArg (fun x:H=>v+x) he.symm
      _=0:=add_neg_cancel v
  exact hv ((smul_eq_zero.mp hz).resolve_left (by norm_num))
#print axioms XuGap.actualRNGeneratedOddWitness
end XuGap
