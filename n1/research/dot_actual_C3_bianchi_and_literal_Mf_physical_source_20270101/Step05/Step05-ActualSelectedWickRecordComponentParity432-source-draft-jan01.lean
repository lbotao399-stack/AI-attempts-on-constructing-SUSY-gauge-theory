import Step05ActualTaggedRawCenterComponentParity432
import ActualChronologicalWickRouteJoin432
import OriginalActualWickRecordCoverage851

/-! Actual rectangular Wick record removes two endpoints inside
a true connected component. The exact original record coverage,
rather than total degree alone, gives local output parity. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualWickOrderedRecords851 XuGap.ActualWickRecordCoverage851
  XuGap.ActualWickRecordDecoration851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualWickGeneratedBase851 XuGap.MagneticGrid
open OriginalActualCompletePathMatrix948
open Step17Source.Occupied.HardTwo

theorem actualWickRecordComponentParity432 {I Y:Type*}[DecidableEq Y]
    (component:I→Y)(Γ:Y)(l:List I)(t:WickRecord I)
    (ht:t∈actualWickRecords l)
    (hlocal:∀p∈t.pairs,component p.1=component p.2):
    (t.opens.filter (fun i=>component i=Γ)).length%2=
      (l.filter (fun i=>component i=Γ)).length%2:=
  actualTaggedRawCenterComponentParity432 component Γ l t.opens t.pairs
    (actualWickRecordSlots l t ht) hlocal

variable {K Out:Type*}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)(O:PathMatrix K Out)(C:PathMatrix K K)
local instance openOccurrenceFinite432 (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI:∀out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance pairOccurrenceFinite432 (i j:Fin n):Fintype (C.Path (key i) (key j)):=
  C.finite (key i) (key j)
variable (d:∀i,ActualWickPhysicalChoice key O C i)(t:WickRecord (Fin n))

theorem actualSelectedMatchingPairIsSend432
    (ht:t∈actualWickRecords (List.finRange n))(hm:generatedMatch t d)
    (i j:Fin n)(hp:(i,j)∈t.pairs):
    ∃p:C.Path (key i) (key j),d i=.inr (.inl ⟨j,p⟩):=by
  have hn:(pairEndpoints t.pairs).Nodup:=
    (List.nodup_append.mp (actualRecordNodup _ (List.nodup_finRange n) t ht)).2.1
  have h:=actualRecordSend (Function.Embedding.refl (Fin n)) t.pairs hn i j hp
  rw [hm i] at h
  cases hd:d i with
  | inl p=>simp [generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851,hd] at h
  | inr q=>
    cases q with
    | inl p=>
      have hidx:p.1=j:=by
        simpa [generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851,hd] using h
      rcases p with ⟨a,p⟩
      subst a
      exact ⟨p,hd⟩
    | inr p=>simp [generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851,hd] at h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualWickRecordComponentParity432
#print axioms Step17Source.Occupied.Marked.actualSelectedMatchingPairIsSend432
