import Step05ActualSelectedWickRecordComponentParity432

/-! Actual selected rectangular route graph: every true matched
send joins its two source occurrences, so local output-open parity
equals local input-generator parity. No independent local matching.
The actual augmented selected bank's componentOf equality supplies
the hReach receiver. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualWickOrderedRecords851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualWickGeneratedBase851 XuGap.ActualPathMatrixWickRead851
open OriginalActualCompletePathMatrix948
open Step17Source.Occupied.HardTwo
variable {K Out:Type*}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)(O:PathMatrix K Out)(C:PathMatrix K K)
local instance openOccurrenceFinite432 (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI:∀out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance pairOccurrenceFinite432 (i j:Fin n):Fintype (C.Path (key i) (key j)):=
  C.finite (key i) (key j)
variable (d:∀i,ActualWickPhysicalChoice key O C i)
variable {V:Type*}[DecidableEq V][Fintype V]
variable (origin:Fin n→Finset V)(originKey:Fin n→V)
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable (D:V→ActualOutputDecoratedRead N M)
variable (openRead:∀i,OpenOccurrence key O i→ActualOutputDecoratedRead N M)
variable (pairRead:∀i j,C.Path (key i) (key j)→ActualOutputDecoratedRead N M)

theorem actualSelectedWickAugmentedLocalOpenParity432
    {Y:Type*}[DecidableEq Y](component:V⊕Fin n→Y)(Γ:Y)
    (horigin:∀i,originKey i∈origin i)
    (hsite:∀i,(projectedDecoratedSupport N M L cutN (D (originKey i))).Nonempty)
    (hReach:∀v w,(actualWickAugmentedGraph key O C d origin N M L cutN D openRead pairRead).Reachable v w→
      component v=component w)
    (t:WickRecord (Fin n))(ht:t∈actualWickRecords (List.finRange n))(hm:generatedMatch t d):
    let sourceComponent:=fun i=>component (.inl (originKey i))
    (t.opens.filter (fun i=>sourceComponent i=Γ)).length%2=
      ((List.finRange n).filter (fun i=>sourceComponent i=Γ)).length%2:=by
  intro sourceComponent
  apply actualWickRecordComponentParity432 sourceComponent Γ _ t ht
  intro p hp
  obtain ⟨q,hq⟩:=actualSelectedMatchingPairIsSend432 key O C d t ht hm p.1 p.2 hp
  exact hReach _ _ (actualWickSendJoinsSources key O C d origin N M L cutN D openRead pairRead
    p.1 p.2 q hq (originKey p.1) (originKey p.2) (horigin p.1) (horigin p.2)
    (hsite p.1) (hsite p.2))

theorem actualSelectedWickRouteSourceComponent432
    {Y:Type*}(component:V⊕Fin n→Y)(i:Fin n)
    (horigin:originKey i∈origin i)
    (hsite:(projectedDecoratedSupport N M L cutN (D (originKey i))).Nonempty)
    (hReach:∀v w,(actualWickAugmentedGraph key O C d origin N M L cutN D openRead pairRead).Reachable v w→
      component v=component w):
    component (.inl (originKey i))=component (.inr i):=by
  apply hReach
  apply actualWickRouteOrigin_join key O C d origin N M L cutN D openRead pairRead i
    (originKey i) _ hsite
  unfold actualWickRouteOrigin
  split <;> simp [horigin]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualSelectedWickAugmentedLocalOpenParity432
