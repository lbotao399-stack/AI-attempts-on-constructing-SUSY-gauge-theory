import ActualOriginalWickReassemblyJan02
import ActualExplicitAbsoluteAssignmentAssembleJan02

/-! Exact numbered fiber expansion of the original actual matching.
Each fiber gives its independently LEGAL original record, with all
physical sender targets preserved by the absolute-label decode. -/
namespace XuGap.ActualOriginalWickReassemblyJan02
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
 ActualWickRecordDecoration851 ActualWickGeneratedBase851
 ActualRecordPathAssignments851 XuGap.MagneticGrid
variable {n:ℕ} {O:Fin n→Type} {P:(i:Fin n)→Fin n→Type}
  [∀i,Fintype (O i)] [∀i j,Fintype (P i j)]
variable {Γ:Type} [DecidableEq Γ] [Fintype Γ]
variable (d:∀i,SlotChoice (O:=O) (P:=P) i)(owner:Fin n→Γ)

/-- The local actual record is on the increasing list of GLOBAL
numbered positions of its physical fiber. The original increasing
local embedding (the exact order-preserving finite enumeration)
lifts its original record to this list, without changing sign.
The equality is of absolute decorations, not numerical entries. -/
structure ActualGeneratedFiberJan02(c:Γ) where
  record:WickRecord (Fin n)
  generated:record∈actualWickRecords ((List.finRange n).filter (fun i=>owner i=c))
  decoration:∀i,owner i=c→
    actualRecordDecoration (Function.Embedding.refl _) record.pairs i=
      generatedSlotDecoration i (d i)

variable (F:∀c,ActualGeneratedFiberJan02 d owner c)
noncomputable def actualFiberPairUnionJan02:Finset (Fin n×Fin n):=
  Finset.univ.biUnion (fun c=>(F c).record.pairs.toFinset)

theorem actualFiberPairEndpointsJan02(c:Γ)(p:Fin n×Fin n)
    (hp:p∈(F c).record.pairs):owner p.1=c ∧ owner p.2=c := by
  have hperm:=actualWickRecordSlots _ (F c).record (F c).generated
  obtain ⟨h1,h2⟩:=actualPairEndpointMem p _ hp
  have hm1:=hperm.mem_iff.mp (show p.1∈recordSlots (F c).record from by
    simp [recordSlots,h1])
  have hm2:=hperm.mem_iff.mp (show p.2∈recordSlots (F c).record from by
    simp [recordSlots,h2])
  exact ⟨(List.mem_filter.mp hm1).2,(List.mem_filter.mp hm2).2⟩

theorem actualFiberPairUnionValidJan02:
    ValidMatching (List.finRange n) (actualFiberPairUnionJan02 d owner F) := by
  classical
  constructor
  · intro p hp
    obtain ⟨c,_,hc⟩:=Finset.mem_biUnion.mp hp
    have hc':p∈(F c).record.pairs:=by simpa using hc
    exact ⟨List.mem_finRange _,List.mem_finRange _,
      actualWickForwardPairs id _ ((actualFinRangeSorted n).filter _) _ (F c).generated p hc'⟩
  · intro p hp q hq hne
    obtain ⟨c,_,hc⟩:=Finset.mem_biUnion.mp hp
    obtain ⟨e,_,he⟩:=Finset.mem_biUnion.mp hq
    have hc':p∈(F c).record.pairs:=by simpa using hc
    have he':q∈(F e).record.pairs:=by simpa using he
    have hcE:=actualFiberPairEndpointsJan02 d owner F c p hc'
    have heE:=actualFiberPairEndpointsJan02 d owner F e q he'
    by_cases hce:c=e
    · subst e
      have hn:(pairEndpoints (F c).record.pairs).Nodup:=
        (List.nodup_append.mp (actualRecordNodup _
          ((List.nodup_finRange n).filter _) _ (F c).generated)).2.1
      have hcontra:¬(p.1=q.1 ∨ p.1=q.2 ∨ p.2=q.1 ∨ p.2=q.2):=
        fun h=>hne (actualPairEndpointUnique _ hn p q hc' he' h)
      tauto
    · refine ⟨?_,?_,?_,?_⟩ <;> intro hh
      all_goals (apply hce; aesop)

theorem actualFiberPairUnionSendJan02(i j:Fin n):
    (i,j)∈actualFiberPairUnionJan02 d owner F ↔
      generatedSlotDecoration i (d i)=.send j := by
  classical
  constructor
  · intro h
    obtain ⟨c,_,hc⟩:=Finset.mem_biUnion.mp h
    have hp:(i,j)∈(F c).record.pairs:=by simpa using hc
    have hn:(pairEndpoints (F c).record.pairs).Nodup:=
      (List.nodup_append.mp (actualRecordNodup _
        ((List.nodup_finRange n).filter _) _ (F c).generated)).2.1
    rw [←(F c).decoration i (actualFiberPairEndpointsJan02 d owner F c (i,j) hp).1]
    exact actualRecordSend _ _ hn i j hp
  · intro h
    have hh := (F (owner i)).decoration i rfl
    rw [h] at hh
    obtain ⟨k,hk,hkj⟩:=actualRecordSendIff _ _ i j hh
    have he:k=j:=hkj
    subst k
    exact Finset.mem_biUnion.mpr ⟨owner i,Finset.mem_univ _,by simpa using hk⟩

theorem actualFiberPairUnionAcceptJan02(j:Fin n):
    (∃i,(i,j)∈actualFiberPairUnionJan02 d owner F) ↔
      generatedSlotDecoration j (d j)=.accept := by
  classical
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨c,_,hc⟩:=Finset.mem_biUnion.mp h
    have hp:(i,j)∈(F c).record.pairs:=by simpa using hc
    have hn:(pairEndpoints (F c).record.pairs).Nodup:=
      (List.nodup_append.mp (actualRecordNodup _
        ((List.nodup_finRange n).filter _) _ (F c).generated)).2.1
    rw [←(F c).decoration j (actualFiberPairEndpointsJan02 d owner F c (i,j) hp).2]
    exact actualRecordAccept _ _ hn i j hp
  · intro h
    have hh := (F (owner j)).decoration j rfl
    rw [h] at hh
    obtain ⟨i,hi⟩:=actualRecordAcceptIff _ _ j hh
    exact ⟨i,Finset.mem_biUnion.mpr ⟨owner j,Finset.mem_univ _,by simpa using hi⟩⟩

theorem actualGeneratedMatchFromFibersJan02:
    ∃!t,t∈actualOrderedRecordRoster n ∧ generatedMatch t d:=
  actualGeneratedMatchRealizes d (actualFiberPairUnionJan02 d owner F)
    (actualFiberPairUnionValidJan02 d owner F)
    (actualFiberPairUnionSendJan02 d owner F)
    (actualFiberPairUnionAcceptJan02 d owner F)

end XuGap.ActualOriginalWickReassemblyJan02
