import ActualOldNativeCurrentOptionalGasKey432
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {Optional V C γ Z:Type}[DecidableEq Optional][Fintype γ]
def actualOldNativeSelectedOptionalFiber432
    (O:Finset Optional)(key:O→V)(p:V→C)(c:C):Finset Optional:=by
  classical
  exact (O.attach.filter fun q=>p (key q)=c).image Subtype.val

theorem actualOldNativeSelectedOptionalFiberMem432
    (O:Finset Optional)(key:O→V)(p:V→C)(c:C)(q:O):
    q.val∈actualOldNativeSelectedOptionalFiber432 O key p c↔p (key q)=c:=by
  classical
  unfold actualOldNativeSelectedOptionalFiber432
  constructor
  · intro h
    obtain ⟨q',hq',he⟩:=Finset.mem_image.mp h
    have hq:= (Finset.mem_filter.mp hq').2
    have heq:q'=q:=Subtype.ext he
    simpa [heq] using hq
  · intro h
    exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,h⟩,rfl⟩

theorem actualOldNativeSelectedOptionalRatioBase432
    (Opt:Finset Optional)(ratioKey:γ↪Optional)(hR:∀j,ratioKey j∈Opt)
    (v:Optional→Z→ℂ)(Ratio:γ→Z→ℂ)(hRatio:∀j z,v (ratioKey j) z=Ratio j z)(z:Z):
    (∏q∈Opt,v q z)=
      (∏j:γ,Ratio j z)*(∏q∈Opt \ Finset.univ.image ratioKey,v q z):=by
  classical
  have hsub:Finset.univ.image ratioKey⊆Opt:=by
    intro q hq
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hq
    exact hR j
  have hP:(∏q∈Finset.univ.image ratioKey,v q z)=∏j:γ,Ratio j z:=by
    rw [Finset.prod_image]
    · simp_rw [hRatio]
    · exact fun _ _ _ _ he=>ratioKey.injective he
  rw [←hP]
  exact (Finset.prod_sdiff hsub).symm.trans (mul_comm _ _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedOptionalFiberMem432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedOptionalRatioBase432
