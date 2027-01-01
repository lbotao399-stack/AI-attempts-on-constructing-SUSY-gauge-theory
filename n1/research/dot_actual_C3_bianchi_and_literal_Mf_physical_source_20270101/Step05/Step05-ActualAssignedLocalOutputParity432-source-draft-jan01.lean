import Step05ActualAssignedTargetOpenIff432
import Step05ActualSelectedWickRecordComponentParity432

/-! Actual local emitted target list length equals local original
Wick opens before canonical sort. Canonical nonzero word preserves
that length; repeated targets annihilate instead of change parity. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualWickOrderedRecords851 XuGap.ActualWickRecordCoverage851
  XuGap.ActualRecordPathAssignments851 XuGap.ActualWickGeneratedBase851
  XuGap.ActualSignedWickAssignmentRead851
variable {n:ℕ}{Out:Type}[LinearOrder Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]

def actualAssignedLocalOutputWord432 {Y:Type*}[DecidableEq Y]
    (target:∀i,O i→Out)(d:∀i,SlotChoice (O:=O) (P:=P) i)
    (component:Fin n→Y)(Γ:Y):List Out:=
  ((List.finRange n).filter (fun i=>component i=Γ)).filterMap
    (fun i=>actualAssignedTarget target i (d i))

theorem actualAssignedLocalOutputLength432 {Y:Type*}[DecidableEq Y]
    (target:∀i,O i→Out)(t:WickRecord (Fin n))(d:∀i,SlotChoice (O:=O) (P:=P) i)
    (ht:t∈actualWickRecords (List.finRange n))(hm:generatedMatch t d)
    (component:Fin n→Y)(Γ:Y):
    (actualAssignedLocalOutputWord432 target d component Γ).length=
      (t.opens.filter (fun i=>component i=Γ)).length:=by
  classical
  unfold actualAssignedLocalOutputWord432
  rw [List.length_filterMap_eq_countP,←List.length_filter_eq_countP]
  let l:=((List.finRange n).filter (fun i=>component i=Γ)).filter
      (fun i=>(actualAssignedTarget target i (d i)).isSome)
  let r:=t.opens.filter (fun i=>component i=Γ)
  change l.length=r.length
  have he:l.toFinset=r.toFinset:=by
    ext i
    simp [l,r,actualAssignedTargetOpenIff432 target t d ht hm]
    tauto
  have hl:l.Nodup:=((List.nodup_finRange n).filter _).filter _
  have hr:r.Nodup:=((List.nodup_append.mp
    (actualRecordNodup _ (List.nodup_finRange n) t ht)).1).filter _
  rw [←List.toFinset_card_of_nodup hl,←List.toFinset_card_of_nodup hr,he]

theorem actualAssignedLocalOutputParity432 {Y:Type*}[DecidableEq Y]
    (target:∀i,O i→Out)(t:WickRecord (Fin n))(d:∀i,SlotChoice (O:=O) (P:=P) i)
    (ht:t∈actualWickRecords (List.finRange n))(hm:generatedMatch t d)
    (component:Fin n→Y)(Γ:Y)
    (hlocal:∀p∈t.pairs,component p.1=component p.2):
    (actualAssignedLocalOutputWord432 target d component Γ).length%2=
      ((List.finRange n).filter (fun i=>component i=Γ)).length%2:=by
  rw [actualAssignedLocalOutputLength432 target t d ht hm component Γ]
  exact actualWickRecordComponentParity432 component Γ _ t ht hlocal

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualAssignedLocalOutputParity432
