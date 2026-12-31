import OriginalActualWickRecordDecoration851
import OriginalActualCanonicalOpenWord851
import Mathlib.Tactic

/-! Actual ordered Wick record uniqueness. Recover the suffix
from an actual first contraction by sorted reinsertion of its
literal accepted occurrence with exactly the same sign. No
matching multiplicity is charged. -/
namespace XuGap.ActualWickUniqueness851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
 ActualWickRecordDecoration851 ActualCanonicalOpenWord851
variable {S:Type}[LinearOrder S]

omit [LinearOrder S] in
theorem actualFirstContractSublist (i:S)(w:List S):
    ∀ t∈firstContractRecords i w,t.opens.Sublist w:=by
  induction w with
  | nil=>simp [firstContractRecords]
  | cons j w ih=>
    intro t ht
    simp only [firstContractRecords,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨q,hq,rfl⟩
    · exact (List.Sublist.refl w).cons j
    · exact (ih q hq).cons_cons j

omit [LinearOrder S] in
theorem actualWickOpenSublist (w:List S):
    ∀ t∈actualWickRecords w,t.opens.Sublist w:=by
  induction w with
  | nil=>intro t ht; simp [actualWickRecords] at ht; subst t; exact List.Sublist.refl _
  | cons i w ih=>
    intro t ht
    obtain ⟨q,hq,ht⟩:=List.mem_flatMap.mp ht
    simp only [extendFirstRecord,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨p,hp,rfl⟩
    · exact (ih q hq).cons_cons i
    · exact ((actualFirstContractSublist i q.opens p hp).trans (ih q hq)).cons i

theorem actualInsertHead (j:S)(w:List S)(h:∀ k∈w,j<k):
    insertOpen j w=some (1,j::w):=by
  cases w with
  | nil=>rfl
  | cons k w=>
    have hjk:=h k (List.mem_cons_self)
    simp [insertOpen,ne_of_lt hjk,hjk]

theorem actualFirstContractInsertInverse (i:S)(w:List S)(hw:w.Pairwise (·<·)):
    ∀ t∈firstContractRecords i w,∃ j∈w,t.pairs=[(i,j)] ∧
      insertOpen j t.opens=some (t.sign,w):=by
  induction w with
  | nil=>simp [firstContractRecords]
  | cons k w ih=>
    intro t ht
    have hh:=List.pairwise_cons.mp hw
    simp only [firstContractRecords,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨q,hq,rfl⟩
    · exact ⟨k,List.mem_cons_self,rfl,actualInsertHead k w hh.1⟩
    · obtain ⟨j,hj,hp,hi⟩:=ih hh.2 q hq
      have hk:=hh.1 j hj
      refine ⟨j,List.mem_cons_of_mem _ hj,hp,?_⟩
      simp [insertOpen,ne_of_gt hk,not_lt_of_ge hk.le,hi]

omit [LinearOrder S] in
theorem actualFirstContractNoDuplicate (i:S)(w:List S)(hw:w.Nodup):
    (firstContractRecords i w).Nodup:=by
  induction w with
  | nil=>simp [firstContractRecords]
  | cons k w ih=>
    have hh:=List.nodup_cons.mp hw
    simp only [firstContractRecords,List.nodup_cons]
    constructor
    · intro hz
      obtain ⟨q,hq,he⟩:=List.mem_map.mp hz
      obtain ⟨j,hj,hp⟩:=actualFirstContractPair i w q hq
      have hpair:=congrArg WickRecord.pairs he
      change q.pairs=[(i,k)] at hpair
      rw [hp] at hpair
      have hjk:j=k:=(Prod.mk.inj (List.cons.inj hpair).1).2
      exact hh.1 (hjk ▸ hj)
    · apply (ih hh.2).map
      intro a b he
      cases a; cases b
      simp at he ⊢
      exact he

omit [LinearOrder S] in
theorem actualExtendNoDuplicate (i:S)(t:WickRecord S)(hw:t.opens.Nodup)(hs:t.sign≠0):
    (extendFirstRecord i t).Nodup:=by
  simp only [extendFirstRecord,List.nodup_cons]
  constructor
  · intro hz
    obtain ⟨q,hq,he⟩:=List.mem_map.mp hz
    obtain ⟨j,_,hp⟩:=actualFirstContractPair i t.opens q hq
    have hp':q.pairs++t.pairs=t.pairs:=congrArg WickRecord.pairs he
    have hl:=congrArg List.length hp'
    simp [hp] at hl
  · apply (actualFirstContractNoDuplicate i t.opens hw).map
    intro a b he
    have heo:=congrArg (fun r:WickRecord S=>r.opens) he
    have hep:=congrArg (fun r:WickRecord S=>r.pairs) he
    have hes:=congrArg (fun r:WickRecord S=>r.sign) he
    have ho:a.opens=b.opens:=heo
    have hp:a.pairs=b.pairs:=List.append_cancel_right hep
    have hs':a.sign=b.sign:=mul_right_cancel₀ hs hes
    cases a; cases b; simp_all

noncomputable def recoverActualSuffix (i:S)(t:WickRecord S):Option (WickRecord S):=
  match t.pairs with
  | []=>some ⟨t.opens.tail,[],t.sign⟩
  | (k,j)::ps=>if k=i then
      (insertOpen j t.opens).map (fun q=>⟨q.2,ps,t.sign/q.1⟩)
    else some ⟨t.opens.tail,t.pairs,t.sign⟩

theorem actualRecoverSuffix (i:S)(t:WickRecord S)(hFar:∀ p∈t.pairs,p.1≠i)
    (hSorted:t.opens.Pairwise (·<·)):
    ∀ q∈extendFirstRecord i t,recoverActualSuffix i q=some t:=by
  intro q hq
  simp only [extendFirstRecord,List.mem_cons,List.mem_map] at hq
  rcases hq with rfl|⟨p,hp,rfl⟩
  · cases ht:t.pairs with
    | nil=>simp [recoverActualSuffix]; cases t; simp_all
    | cons a ps=>
      have ha:=hFar a (by rw [ht]; exact List.mem_cons_self)
      simp [recoverActualSuffix,ha]; cases t; simp_all
  · obtain ⟨j,_,he,hi⟩:=actualFirstContractInsertInverse i t.opens hSorted p hp
    have hs:p.sign≠0:=by
      have hN:=actualFirstContractSign i t.opens p hp
      intro hz
      rw [hz,norm_zero] at hN
      norm_num at hN
    simp [recoverActualSuffix,he,hi,hs]

theorem actualWickRecordsNoDuplicate (w:List S)(hw:w.Pairwise (·<·)):
    (actualWickRecords w).Nodup:=by
  induction w with
  | nil=>simp [actualWickRecords]
  | cons i w ih=>
    have hh:=List.pairwise_cons.mp hw
    have hnd:w.Nodup:=hh.2.imp (fun h=>ne_of_lt h)
    have hi:i∉w:=fun h=>lt_irrefl i (hh.1 i h)
    have hs:∀ t∈actualWickRecords w,t.opens.Pairwise (·<·):=
      fun t ht=>hh.2.sublist (actualWickOpenSublist w t ht)
    have hf:∀ t∈actualWickRecords w,∀ p∈t.pairs,p.1≠i:=by
      intro t ht p hp h
      have hmem: p.1∈recordSlots t:=List.mem_append_right _
        (actualPairEndpointMem p t.pairs hp).1
      exact hi (h ▸ (actualWickRecordSlots w t ht).mem_iff.mp hmem)
    rw [actualWickRecords,List.nodup_flatMap]
    refine ⟨?_,?_⟩
    · intro t ht
      have hn:t.opens.Nodup:=(hs t ht).imp (fun h=>ne_of_lt h)
      have hz:t.sign≠0:=by
        have he:=actualWickSign w t ht
        intro h
        rw [h,norm_zero] at he
        norm_num at he
      exact actualExtendNoDuplicate i t hn hz
    · apply (ih hh.2).imp_of_mem
      intro a b ha hb hne q hqa hqb
      have h1:=actualRecoverSuffix i a (hf a ha) (hs a ha) q hqa
      have h2:=actualRecoverSuffix i b (hf b hb) (hs b hb) q hqb
      exact hne (Option.some.inj (h1.symm.trans h2))

/-- Same ordered open and pair lists imply the same actual pairing
sign (not a free choice), by the inverse of the first contraction. -/
theorem actualWickRecordDataUnique (w:List S)(hw:w.Pairwise (·<·)):
    ∀ a∈actualWickRecords w,∀ b∈actualWickRecords w,
      a.opens=b.opens→a.pairs=b.pairs→a=b:=by
  induction w with
  | nil=>
    intro a ha b hb _ _
    simp [actualWickRecords] at ha hb
    exact ha.trans hb.symm
  | cons i w ih=>
    have hh:=List.pairwise_cons.mp hw
    have hi:i∉w:=fun h=>lt_irrefl i (hh.1 i h)
    have hOut:∀ t∈actualWickRecords w,∀j∈t.opens,j≠i:=by
      intro t ht j hj he
      exact hi (he ▸ actualOpenInInput w t ht j hj)
    intro a ha b hb ho hp
    obtain ⟨q,hq,ha⟩:=List.mem_flatMap.mp ha
    obtain ⟨r,hr,hb⟩:=List.mem_flatMap.mp hb
    simp only [extendFirstRecord,List.mem_cons,List.mem_map] at ha hb
    rcases ha with ra|⟨p,hp',ra⟩
    · subst a
      rcases hb with rb|⟨z,hz,rb⟩
      · subst b
        have he:=ih hh.2 q hq r hr (List.cons.inj ho).2 hp
        subst r
        rfl
      · subst b
        exfalso
        have hs:i∈z.opens:=by rw [←ho]; exact List.mem_cons_self
        exact hOut r hr i ((actualFirstContractSublist i r.opens z hz).subset hs) rfl
    · subst a
      rcases hb with rb|⟨z,hz,rb⟩
      · subst b
        exfalso
        have hs:i∈p.opens:=by rw [ho]; exact List.mem_cons_self
        exact hOut q hq i ((actualFirstContractSublist i q.opens p hp').subset hs) rfl
      · subst b
        have hsQ:=hh.2.sublist (actualWickOpenSublist w q hq)
        have hsR:=hh.2.sublist (actualWickOpenSublist w r hr)
        obtain ⟨j,_,hj,hjI⟩:=actualFirstContractInsertInverse i q.opens hsQ p hp'
        obtain ⟨k,_,hk,hkI⟩:=actualFirstContractInsertInverse i r.opens hsR z hz
        change p.pairs++q.pairs=z.pairs++r.pairs at hp
        rw [hj,hk] at hp
        have hjk:j=k:=(Prod.mk.inj (List.cons.inj hp).1).2
        subst k
        have hI:some (p.sign,q.opens)=some (z.sign,r.opens):=by
          rw [←hjI,ho,hkI]
        have he:=Prod.mk.inj (Option.some.inj hI)
        have hqr:=ih hh.2 q hq r hr he.2 (List.cons.inj hp).2
        subst r
        simp only [WickRecord.mk.injEq]
        exact ⟨ho,by rw [hj,hk],congrArg (fun x=>x*q.sign) he.1⟩

/-- Original input order induces increasing sender order on the
actual pair list. -/
theorem actualWickPairSorted (w:List S)(hw:w.Pairwise (·<·)):
    ∀ t∈actualWickRecords w,t.pairs.Pairwise (fun p q=>p.1<q.1):=by
  induction w with
  | nil=>intro t ht; simp [actualWickRecords] at ht; subst t; simp
  | cons i w ih=>
    intro t ht
    have hh:=List.pairwise_cons.mp hw
    obtain ⟨q,hq,ht⟩:=List.mem_flatMap.mp ht
    simp only [extendFirstRecord,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨p,hp,rfl⟩
    · exact ih hh.2 q hq
    · obtain ⟨j,_,he⟩:=actualFirstContractPair i q.opens p hp
      change (p.pairs++q.pairs).Pairwise _
      rw [he]
      refine List.pairwise_cons.mpr ⟨?_,ih hh.2 q hq⟩
      intro z hz
      exact hh.1 z.1 ((actualWickRecordSlots w q hq).mem_iff.mp
        (List.mem_append_right _ (actualPairEndpointMem z q.pairs hz).1))

theorem eqOrderedListsOfSameMembers {A:Type*}(k:A→S):
    ∀ a b:List A,a.Pairwise (fun p q=>k p<k q)→b.Pairwise (fun p q=>k p<k q)→
      (∀x,x∈a↔x∈b)→a=b:=by
  classical
  intro a
  induction a with
  | nil=>
    intro b _ _ h
    cases b with
    | nil=>rfl
    | cons j b=>exact False.elim (by simpa using (h j).2 List.mem_cons_self)
  | cons i a ih=>
    intro b ha hb he
    cases b with
    | nil=>exact False.elim (by simpa using (he i).1 List.mem_cons_self)
    | cons j b=>
      have hai:=List.pairwise_cons.mp ha
      have hbj:=List.pairwise_cons.mp hb
      have hij:i=j:=by
        by_contra h
        have h1:i∈b:=(List.mem_cons.mp ((he i).1 List.mem_cons_self)).resolve_left h
        have h2:j∈a:=(List.mem_cons.mp ((he j).2 List.mem_cons_self)).resolve_left (Ne.symm h)
        exact lt_asymm (hai.1 j h2) (hbj.1 i h1)
      subst j
      congr 1
      apply ih b hai.2 hbj.2
      intro z
      constructor
      · intro hz
        have hzi:z≠i:=fun h=>lt_irrefl (k i) (h ▸ hai.1 z hz)
        exact (List.mem_cons.mp ((he z).1 (List.mem_cons_of_mem _ hz))).resolve_left hzi
      · intro hz
        have hzi:z≠i:=fun h=>lt_irrefl (k i) (h ▸ hbj.1 z hz)
        exact (List.mem_cons.mp ((he z).2 (List.mem_cons_of_mem _ hz))).resolve_left hzi

omit [LinearOrder S] in
theorem actualPairExistsFromDecoration (w:List S)(hw:w.Nodup)
    (t:WickRecord S)(ht:t∈actualWickRecords w)(i j:S):
    (i,j)∈t.pairs ↔ actualRecordDecoration (Function.Embedding.refl S) t.pairs i=.send j:=by
  have hn:(pairEndpoints t.pairs).Nodup:=(List.nodup_append.mp (actualRecordNodup w hw t ht)).2.1
  constructor
  · exact actualRecordSend _ _ hn i j
  · intro h
    obtain ⟨k,hk,he⟩:=actualRecordSendIff (Function.Embedding.refl S) t.pairs i j h
    change k=j at he
    subst k
    exact hk

theorem actualOpenNotEndpoint {S:Type*}(t:WickRecord S)(hn:(recordSlots t).Nodup)(i:S)(hi:i∈t.opens):
    i∉pairEndpoints t.pairs:=fun hx=>(List.nodup_append.mp hn).2.2 i hi i hx rfl

/-- The actual full ordered physical decoration determines a record,
    including its pairing sign; no independent multiplicity bound. -/
theorem actualWickDecorationInjective (w:List S)(hw:w.Pairwise (·<·))
    (a b:WickRecord S)(ha:a∈actualWickRecords w)(hb:b∈actualWickRecords w)
    (he:actualRecordDecoration (Function.Embedding.refl S) a.pairs=
      actualRecordDecoration (Function.Embedding.refl S) b.pairs):a=b:=by
  have hn:w.Nodup:=hw.imp (fun h=>ne_of_lt h)
  have hp:∀ p:S×S,p∈a.pairs↔p∈b.pairs:=by
    rintro ⟨i,j⟩
    rw [actualPairExistsFromDecoration w hn a ha i j,actualPairExistsFromDecoration w hn b hb i j,he]
  have hp':a.pairs=b.pairs:=eqOrderedListsOfSameMembers (fun p:S×S=>p.1) a.pairs b.pairs
    (actualWickPairSorted w hw a ha) (actualWickPairSorted w hw b hb) hp
  have ho:∀ i,i∈a.opens↔i∈b.opens:=by
    intro i
    constructor
    · intro hi
      have hw':i∈w:=actualOpenInInput w a ha i hi
      have hb':i∈recordSlots b:=(actualWickRecordSlots w b hb).mem_iff.mpr hw'
      have hno:=actualOpenNotEndpoint a (actualRecordNodup w hn a ha) i hi
      rw [hp'] at hno
      exact (List.mem_append.mp hb').resolve_right hno
    · intro hi
      have hw':i∈w:=actualOpenInInput w b hb i hi
      have ha':i∈recordSlots a:=(actualWickRecordSlots w a ha).mem_iff.mpr hw'
      have hno:=actualOpenNotEndpoint b (actualRecordNodup w hn b hb) i hi
      rw [←hp'] at hno
      exact (List.mem_append.mp ha').resolve_right hno
  have ho':a.opens=b.opens:=eqOrderedListsOfSameMembers id a.opens b.opens
    (hw.sublist (actualWickOpenSublist w a ha)) (hw.sublist (actualWickOpenSublist w b hb)) ho
  exact actualWickRecordDataUnique w hw a ha b hb ho' hp'

end XuGap.ActualWickUniqueness851
#print axioms XuGap.ActualWickUniqueness851.actualFirstContractSublist
#print axioms XuGap.ActualWickUniqueness851.actualWickOpenSublist
#print axioms XuGap.ActualWickUniqueness851.actualFirstContractInsertInverse
#print axioms XuGap.ActualWickUniqueness851.actualFirstContractNoDuplicate
#print axioms XuGap.ActualWickUniqueness851.actualExtendNoDuplicate
#print axioms XuGap.ActualWickUniqueness851.actualRecoverSuffix
#print axioms XuGap.ActualWickUniqueness851.actualWickRecordsNoDuplicate

#print axioms XuGap.ActualWickUniqueness851.actualWickRecordDataUnique

#print axioms XuGap.ActualWickUniqueness851.actualWickPairSorted
#print axioms XuGap.ActualWickUniqueness851.eqOrderedListsOfSameMembers
#print axioms XuGap.ActualWickUniqueness851.actualPairExistsFromDecoration
#print axioms XuGap.ActualWickUniqueness851.actualOpenNotEndpoint
#print axioms XuGap.ActualWickUniqueness851.actualWickDecorationInjective
