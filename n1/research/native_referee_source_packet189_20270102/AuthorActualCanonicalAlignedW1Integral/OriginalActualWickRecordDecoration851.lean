import OriginalActualWickRecordCoverage851
import OriginalActualJoinedMatchingReproved432
import Mathlib.Tactic

/-! Derive literal valid decorations from the ordered Wick records.
The actual occurrence key, not a numerical field/site value, identifies
each sender and acceptor. Pair endpoint disjointness is a consequence
of the preceding occurrence-permutation theorem. -/
namespace XuGap.ActualWickRecordDecoration851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
open XuGap.MagneticGrid
variable {S K:Type}

theorem actualPairEndpointMem (p:S×S)(ps:List (S×S))(hp:p∈ps):
    p.1∈pairEndpoints ps ∧ p.2∈pairEndpoints ps:=by
  constructor
  · exact List.mem_flatMap.mpr ⟨p,hp,by simp⟩
  · exact List.mem_flatMap.mpr ⟨p,hp,by simp⟩

theorem actualPairEndpointUnique (ps:List (S×S))(h:(pairEndpoints ps).Nodup):
    ∀ p q:S×S,p∈ps→q∈ps→
      (p.1=q.1 ∨ p.1=q.2 ∨ p.2=q.1 ∨ p.2=q.2)→p=q:=by
  induction ps with
  | nil=>simp
  | cons a ps ih=>
    have hh:(a.1::a.2::pairEndpoints ps).Nodup:=h
    obtain ⟨ha,hrest⟩:=List.nodup_cons.mp hh
    obtain ⟨hb,hn⟩:=List.nodup_cons.mp hrest
    intro p q hp hq he
    rcases List.mem_cons.mp hp with hpa|hp'
    · subst p
      rcases List.mem_cons.mp hq with hqa|hq'
      · exact hqa.symm
      · exfalso
        obtain ⟨h1,h2⟩:=actualPairEndpointMem q ps hq'
        rcases he with h|h|h|h
        · exact ha (List.mem_cons_of_mem _ (h.symm ▸ h1))
        · exact ha (List.mem_cons_of_mem _ (h.symm ▸ h2))
        · exact hb (h.symm ▸ h1)
        · exact hb (h.symm ▸ h2)
    · rcases List.mem_cons.mp hq with hqa|hq'
      · subst q
        exfalso
        obtain ⟨h1,h2⟩:=actualPairEndpointMem p ps hp'
        rcases he with h|h|h|h
        · exact ha (List.mem_cons_of_mem _ (h ▸ h1))
        · exact hb (h ▸ h1)
        · exact ha (List.mem_cons_of_mem _ (h ▸ h2))
        · exact hb (h ▸ h2)
      · exact ih hn p q hp' hq' he

theorem actualPairEndpointDistinct (ps:List (S×S))(h:(pairEndpoints ps).Nodup):
    ∀ p:S×S,p∈ps→p.1≠p.2:=by
  induction ps with
  | nil=>simp
  | cons a ps ih=>
    have hh:(a.1::a.2::pairEndpoints ps).Nodup:=h
    obtain ⟨ha,hrest⟩:=List.nodup_cons.mp hh
    obtain ⟨_,hn⟩:=List.nodup_cons.mp hrest
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · intro he
      exact ha (List.mem_cons.mpr (Or.inl he))
    · exact ih hn p hp

theorem actualPairCannotSendAccept (ps:List (S×S))(h:(pairEndpoints ps).Nodup)
    (i j k:S)(hp:(i,j)∈ps)(hq:(k,i)∈ps):False:=by
  have he:=actualPairEndpointUnique ps h (i,j) (k,i) hp hq (Or.inr (Or.inl rfl))
  exact actualPairEndpointDistinct ps h (i,j) hp (Prod.mk.inj he).2.symm

noncomputable def actualRecordDecoration (key:S↪K)(ps:List (S×S))(i:S):ActualJoinedDecoration432 K:=by
  classical
  exact if h:∃j,(i,j)∈ps then .send (key (Classical.choose h))
    else if ∃j,(j,i)∈ps then .accept else .openSlot

theorem actualRecordSend (key:S↪K)(ps:List (S×S))(h:(pairEndpoints ps).Nodup)(i j:S)(hp:(i,j)∈ps):
    actualRecordDecoration key ps i=.send (key j):=by
  classical
  let he:∃a,(i,a)∈ps:=⟨j,hp⟩
  unfold actualRecordDecoration
  rw [dif_pos he]
  have hu:=actualPairEndpointUnique ps h (i,Classical.choose he) (i,j)
    (Classical.choose_spec he) hp (Or.inl rfl)
  rw [(Prod.mk.inj hu).2]

theorem actualRecordAccept (key:S↪K)(ps:List (S×S))(h:(pairEndpoints ps).Nodup)(i j:S)(hp:(i,j)∈ps):
    actualRecordDecoration key ps j=.accept:=by
  classical
  have hn:¬∃ k,(j,k)∈ps:=by
    rintro ⟨k,hk⟩
    exact actualPairCannotSendAccept ps h j k i hk hp
  unfold actualRecordDecoration
  rw [dif_neg hn,if_pos ⟨i,hp⟩]

theorem actualRecordSendIff (key:S↪K)(ps:List (S×S))(i:S)(k:K):
    actualRecordDecoration key ps i=.send k→∃ j,(i,j)∈ps ∧ key j=k:=by
  classical
  unfold actualRecordDecoration
  split
  · next h =>
      intro he
      exact ⟨Classical.choose h,Classical.choose_spec h,ActualJoinedDecoration432.send.inj he⟩
  · split <;> intro he <;> contradiction

theorem actualRecordAcceptIff (key:S↪K)(ps:List (S×S))(i:S):
    actualRecordDecoration key ps i=.accept→∃ j,(j,i)∈ps:=by
  classical
  unfold actualRecordDecoration
  split
  · intro he; contradiction
  · split
    · next h => exact fun _=>h
    · intro he; contradiction

theorem actualWickGeneratedValidDecoration [LT K](key:S↪K)(w:List S)(hw:w.Nodup)
    (ho:w.Pairwise (fun i j=>key i<key j))(t:WickRecord S)(ht:t∈actualWickRecords w):
    actualJoinedDecorationValid432 key (actualRecordDecoration key t.pairs):=by
  classical
  have hn:(pairEndpoints t.pairs).Nodup:=
    (List.nodup_append.mp (actualRecordNodup w hw t ht)).2.1
  apply actualJoinedValidOfIncidence432
  · intro s
    obtain ⟨k,hk⟩:=s.property
    obtain ⟨j,hp,hj⟩:=actualRecordSendIff key t.pairs s.val k hk
    refine ⟨⟨j,actualRecordAccept key t.pairs hn s.val j hp⟩,?_,?_⟩
    · exact hk.trans (congrArg ActualJoinedDecoration432.send hj.symm)
    · exact actualWickForwardPairs (fun i=>key i) w ho t ht (s.val,j) hp
  · intro a
    obtain ⟨i,hi⟩:=actualRecordAcceptIff key t.pairs a.val a.property
    let s:actualJoinedSender432 (actualRecordDecoration key t.pairs):=
      ⟨i,⟨key a.val,actualRecordSend key t.pairs hn i a.val hi⟩⟩
    refine ⟨s,actualRecordSend key t.pairs hn i a.val hi,?_⟩
    intro q hq
    obtain ⟨j,hp,hj⟩:=actualRecordSendIff key t.pairs q.val (key a.val) hq
    have he:j=a.val:=key.injective hj
    subst j
    exact Subtype.ext (Prod.mk.inj (actualPairEndpointUnique t.pairs hn
       (q.val,a.val) (i,a.val) hp hi (Or.inr (Or.inr (Or.inr rfl))))).1

end XuGap.ActualWickRecordDecoration851
#print axioms XuGap.ActualWickRecordDecoration851.actualPairEndpointMem
#print axioms XuGap.ActualWickRecordDecoration851.actualPairEndpointUnique
#print axioms XuGap.ActualWickRecordDecoration851.actualPairEndpointDistinct
#print axioms XuGap.ActualWickRecordDecoration851.actualPairCannotSendAccept
#print axioms XuGap.ActualWickRecordDecoration851.actualRecordSend
#print axioms XuGap.ActualWickRecordDecoration851.actualRecordAccept
#print axioms XuGap.ActualWickRecordDecoration851.actualRecordSendIff
#print axioms XuGap.ActualWickRecordDecoration851.actualRecordAcceptIff
#print axioms XuGap.ActualWickRecordDecoration851.actualWickGeneratedValidDecoration
