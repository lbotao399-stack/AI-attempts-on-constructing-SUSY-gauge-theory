import ActualOldNativeGlobalFullOwnerRead432
namespace Step17Source.Occupied.Marked
noncomputable section
variable {Owner Key Comp:Type}[DecidableEq Owner]
def actualOldNativeOwnerFiber432
    (owners:Finset Owner)(key:Owner→Key)(p:Key→Comp)(c:Comp):Finset Owner:=by
  classical
  exact owners.filter fun o=>p (key o)=c
theorem actualOldNativeOwnerFiberMem432
    (owners:Finset Owner)(key:Owner→Key)(p:Key→Comp)(c:Comp)
    (hAll:∀o,o∈owners)(o:Owner):
    o∈actualOldNativeOwnerFiber432 owners key p c↔p (key o)=c:=by
  classical
  simp [actualOldNativeOwnerFiber432,hAll]
theorem actualOldNativeOwnerFiberExact432 [Fintype Owner]
    (owners:Finset Owner)(key:Owner→Key)(p:Key→Comp)(c:Comp)
    (hAll:∀o,o∈owners):
    actualOldNativeOwnerFiber432 owners key p c=
      (by classical exact Finset.univ.filter (fun o:Owner=>p (key o)=c)):=by
  classical
  ext o
  simp [actualOldNativeOwnerFiberMem432 owners key p c hAll]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerFiberMem432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerFiberExact432
