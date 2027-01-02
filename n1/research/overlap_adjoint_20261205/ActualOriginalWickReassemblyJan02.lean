import OriginalActualWickGeneratedBase851
import Mathlib.Tactic

/-! Converse to the original ordered Wick coverage: actual records realize
every oriented disjoint matching of numbered positions. Signs are generated
by the original recursion, not assigned independently. -/
namespace XuGap.ActualOriginalWickReassemblyJan02
open ActualWickOrderedRecords851 ActualWickRecordCoverage851 ActualWickUniqueness851
  ActualWickRecordDecoration851 ActualWickGeneratedBase851
  ActualRecordPathAssignments851 XuGap.MagneticGrid
variable {S : Type} [LinearOrder S]

theorem firstContractRealizes (i j : S) (w : List S)
    (hj : j ∈ w) (hn : w.Nodup) :
    ∃ q ∈ firstContractRecords i w, q.pairs = [(i,j)] ∧
      q.opens.Nodup ∧ ∀ k, k ∈ q.opens ↔ k ∈ w ∧ k ≠ j := by
  induction w with
  | nil => simp at hj
  | cons a w ih =>
    by_cases he : a = j
    · subst a
      refine ⟨⟨w,[(i,j)],1⟩,by simp [firstContractRecords],rfl,
        (List.nodup_cons.mp hn).2,?_⟩
      intro k
      have hjw := (List.nodup_cons.mp hn).1
      simp only [List.mem_cons]
      constructor
      · intro hk
        exact ⟨Or.inr hk,fun he=>hjw (he ▸ hk)⟩
      · rintro ⟨hk,hne⟩
        exact hk.resolve_left hne
    · obtain ⟨q,hq,hpairs,hno,hom⟩ :=
        ih ((List.mem_cons.mp hj).resolve_left (Ne.symm he)) (List.nodup_cons.mp hn).2
      refine ⟨⟨a::q.opens,q.pairs,-q.sign⟩,?_,hpairs,?_,?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
      · exact List.nodup_cons.mpr
          ⟨fun ha=>(List.nodup_cons.mp hn).1 ((hom a).mp ha).1,hno⟩
      · intro k
        simp only [List.mem_cons,hom]
        aesop

structure ValidMatching (w : List S) (P : Finset (S×S)) : Prop where
  forward : ∀ p ∈ P, p.1 ∈ w ∧ p.2 ∈ w ∧ p.1 < p.2
  separate : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

theorem actualWickRealizes (w : List S) (hw : w.Pairwise (· < ·))
    (P : Finset (S×S)) (hP : ValidMatching w P) :
    ∃ t ∈ actualWickRecords w, t.pairs.toFinset = P ∧ t.opens.Nodup ∧
      ∀ k, k ∈ t.opens ↔ k ∈ w ∧ ∀ p ∈ P, k ≠ p.1 ∧ k ≠ p.2 := by
  classical
  induction w generalizing P with
  | nil =>
    have h0 : P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun p hp=>by simpa using (hP.forward p hp).1)
    subst P
    exact ⟨⟨[],[],1⟩,by simp [actualWickRecords],by simp,by simp,by simp⟩
  | cons i w ih =>
    have hhead := (List.pairwise_cons.mp hw).1
    have htail := (List.pairwise_cons.mp hw).2
    have notAccept : ∀ p ∈ P, p.2 ≠ i := by
      intro p hp he
      have hp' := hP.forward p hp
      rcases List.mem_cons.mp hp'.1 with hf|hf
      · have hlt:=hp'.2.2
        rw [hf,he] at hlt
        exact (lt_irrefl i) hlt
      · exact (not_lt_of_ge (hhead p.1 hf).le) (he ▸ hp'.2.2)
    by_cases hs : ∃ j, (i,j) ∈ P
    · obtain ⟨j,hij⟩ := hs
      have hpij := hP.forward (i,j) hij
      have hjw : j ∈ w := (List.mem_cons.mp hpij.2.1).resolve_left (notAccept (i,j) hij)
      let Q := P.erase (i,j)
      have hQ : ValidMatching w Q := by
        constructor
        · intro p hp
          obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hp
          have f := hP.forward p hm
          have d := hP.separate p hm (i,j) hij hn
          exact ⟨(List.mem_cons.mp f.1).resolve_left d.1,
            (List.mem_cons.mp f.2.1).resolve_left d.2.2.1,f.2.2⟩
        · intro p hp q hq hn
          exact hP.separate p (Finset.mem_erase.mp hp).2 q (Finset.mem_erase.mp hq).2 hn
      obtain ⟨t,ht,htp,hto,hom⟩ := ih htail Q hQ
      have hjopen : j ∈ t.opens := by
        apply (hom j).mpr
        refine ⟨hjw,?_⟩
        intro p hp
        obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hp
        have d := hP.separate p hm (i,j) hij hn
        exact ⟨Ne.symm d.2.1,Ne.symm d.2.2.2⟩
      obtain ⟨q,hq,hqp,hqo,hqm⟩ := firstContractRealizes i j t.opens hjopen hto
      refine ⟨⟨q.opens,q.pairs++t.pairs,q.sign*t.sign⟩,?_,?_,hqo,?_⟩
      · apply List.mem_flatMap.mpr
        exact ⟨t,ht,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,hq,rfl⟩)⟩
      · have hU:insert (i,j) Q=P:=Finset.insert_erase hij
        rw [←hU]
        ext p
        simp only [List.mem_toFinset,List.mem_append,Finset.mem_insert,hqp,List.mem_singleton]
        have hmem:p∈t.pairs↔p∈Q:=by
          rw [←htp]
          exact List.mem_toFinset.symm
        rw [hmem]
      · intro k
        rw [hqm,hom]
        have he : P = insert (i,j) Q := (Finset.insert_erase hij).symm
        rw [he]
        simp only [Finset.mem_insert,List.mem_cons]
        constructor
        · rintro ⟨⟨hkw,hq⟩,hkj⟩
          have hki : k ≠ i := fun h=> (lt_irrefl i) (h ▸ hhead k hkw)
          refine ⟨Or.inr hkw,?_⟩
          intro p hp
          rcases hp with rfl|hp
          · exact ⟨hki,hkj⟩
          · exact hq p hp
        · rintro ⟨hkw,h⟩
          have hpair := h (i,j) (Or.inl rfl)
          exact ⟨⟨hkw.resolve_left hpair.1,fun p hp=>h p (Or.inr hp)⟩,hpair.2⟩
    · have hQ : ValidMatching w P := by
        constructor
        · intro p hp
          have h := hP.forward p hp
          have hni : p.1 ≠ i := fun e=>hs ⟨p.2,by simpa [←e] using hp⟩
          exact ⟨(List.mem_cons.mp h.1).resolve_left hni,
            (List.mem_cons.mp h.2.1).resolve_left (notAccept p hp),h.2.2⟩
        · exact hP.separate
      obtain ⟨t,ht,hp,hn,hom⟩ := ih htail P hQ
      refine ⟨⟨i::t.opens,t.pairs,t.sign⟩,?_,hp,?_,?_⟩
      · exact List.mem_flatMap.mpr ⟨t,ht,List.mem_cons_self⟩
      · refine List.nodup_cons.mpr ⟨?_,hn⟩
        intro hi
        exact (lt_irrefl i) (hhead i ((hom i).mp hi).1)
      · intro k
        rw [List.mem_cons,hom,List.mem_cons]
        constructor
        · rintro (rfl|⟨hkw,h⟩)
          · refine ⟨Or.inl rfl,?_⟩
            intro p h
            exact ⟨fun e=>hs ⟨p.2,by simpa [e] using h⟩,Ne.symm (notAccept p h)⟩
          · exact ⟨Or.inr hkw,h⟩
        · rintro ⟨(rfl|hkw),h⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hkw,h⟩

variable {n:ℕ} {O:Fin n→Type} {P:(i:Fin n)→Fin n→Type}
  [∀i,Fintype (O i)] [∀i j,Fintype (P i j)]

theorem actualGeneratedMatchRealizes
    (d:∀i,SlotChoice (O:=O) (P:=P) i)
    (pairs:Finset (Fin n×Fin n))
    (hv:ValidMatching (List.finRange n) pairs)
    (send : ∀ i j, (i,j) ∈ pairs ↔
      generatedSlotDecoration i (d i) = .send j)
    (accept : ∀ j, (∃ i,(i,j) ∈ pairs) ↔
      generatedSlotDecoration j (d j) = .accept) :
    ∃! t, t ∈ actualOrderedRecordRoster n ∧ generatedMatch t d := by
  classical
  obtain ⟨t,ht,hpairs,_,_⟩ := actualWickRealizes (List.finRange n)
    (actualFinRangeSorted n) pairs hv
  have hn:(pairEndpoints t.pairs).Nodup :=
    (List.nodup_append.mp (actualRecordNodup _ (List.nodup_finRange n) t ht)).2.1
  have hm:generatedMatch t d := by
    intro i
    cases h : generatedSlotDecoration i (d i) with
    | send j =>
      have hp:(i,j)∈t.pairs := by
        simpa [←hpairs] using (send i j).mpr h
      simpa using actualRecordSend (Function.Embedding.refl _) t.pairs hn i j hp
    | accept =>
      obtain ⟨j,hj⟩ := (accept i).mpr h
      have hp:(j,i)∈t.pairs := by simpa [←hpairs] using hj
      exact actualRecordAccept (Function.Embedding.refl _) t.pairs hn j i hp
    | openSlot =>
      have hs : ¬∃ j,(i,j)∈t.pairs := by
        rintro ⟨j,hj⟩
        have hp:(i,j)∈pairs := by simpa [←hpairs] using hj
        have he := (send i j).mp hp
        rw [h] at he
        contradiction
      have ha : ¬∃ j,(j,i)∈t.pairs := by
        rintro ⟨j,hj⟩
        have hp:(j,i)∈pairs := by simpa [←hpairs] using hj
        have he := (accept i).mp ⟨j,hp⟩
        rw [h] at he
        contradiction
      simp [actualRecordDecoration,hs,ha]
  refine ⟨t,⟨by simpa [actualOrderedRecordRoster] using ht,hm⟩,?_⟩
  intro u hu
  exact actualWickDecorationInjective _ (actualFinRangeSorted n) u t
    (by simpa [actualOrderedRecordRoster] using hu.1) ht
    (funext (fun i=>(hu.2 i).trans (hm i).symm))

/-- Exact combinatorial criterion for the original generated
matching, stated in terms of its literal directed send and
accept decorations. The original chronological order and
endpoint uniqueness are structural, not numerical nonzero
tests. -/
theorem actualGeneratedMatchFromSendFactsJan02
    (d:∀i,SlotChoice (O:=O) (P:=P) i)
    (hforward:∀i j,generatedSlotDecoration i (d i)=.send j→i<j)
    (haccept:∀i j,generatedSlotDecoration i (d i)=.send j→
      generatedSlotDecoration j (d j)=.accept)
    (hunique:∀i k j,generatedSlotDecoration i (d i)=.send j→
      generatedSlotDecoration k (d k)=.send j→i=k)
    (hsurj:∀j,generatedSlotDecoration j (d j)=.accept→
      ∃i,generatedSlotDecoration i (d i)=.send j):
    ∃!t,t∈actualOrderedRecordRoster n∧generatedMatch t d:=by
  classical
  let pairs:Finset (Fin n×Fin n):=Finset.univ.filter
    (fun ij=>generatedSlotDecoration ij.1 (d ij.1)=.send ij.2)
  have hm:∀i j,(i,j)∈pairs↔generatedSlotDecoration i (d i)=.send j:=by
    intro i j; simp [pairs]
  have hv:ValidMatching (List.finRange n) pairs:=by
    constructor
    · intro q hq
      exact ⟨List.mem_finRange q.1,List.mem_finRange q.2,hforward q.1 q.2 ((hm _ _).mp hq)⟩
    · intro q hq r hr hneq
      have hq':= (hm q.1 q.2).mp hq
      have hr':= (hm r.1 r.2).mp hr
      refine ⟨?_,?_,?_,?_⟩
      · intro he
        have hh:q.2=r.2:=by
          rw [he,hr'] at hq'
          injection hq' with hh
          exact hh.symm
        exact hneq (Prod.ext he hh)
      · intro he
        have hh:=haccept r.1 r.2 hr'
        rw [he,hh] at hq'
        cases hq'
      · intro he
        have hh:=haccept q.1 q.2 hq'
        rw [he,hr'] at hh
        cases hh
      · intro he
        have hh:r.1=q.1:=hunique r.1 q.1 q.2 (by simpa [he] using hr') hq'
        exact hneq (Prod.ext hh.symm he)
  apply actualGeneratedMatchRealizes d pairs hv hm
  intro j
  constructor
  · rintro ⟨i,hi⟩; exact haccept i j ((hm i j).mp hi)
  · intro hj; obtain ⟨i,hi⟩:=hsurj j hj; exact ⟨i,(hm i j).mpr hi⟩

/-- Any genuine original generated record supplies precisely
the structural directed facts used by the converse. -/
theorem actualGeneratedMatchSendFactsJan02
    (d:∀i,SlotChoice (O:=O) (P:=P) i)(t:WickRecord (Fin n))
    (ht:t∈actualOrderedRecordRoster n)(hm:generatedMatch t d):
    (∀i j,generatedSlotDecoration i (d i)=.send j→i<j)∧
    (∀i j,generatedSlotDecoration i (d i)=.send j→generatedSlotDecoration j (d j)=.accept)∧
    (∀i k j,generatedSlotDecoration i (d i)=.send j→generatedSlotDecoration k (d k)=.send j→i=k)∧
    (∀j,generatedSlotDecoration j (d j)=.accept→∃i,generatedSlotDecoration i (d i)=.send j):=by
  classical
  have ht0:t∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using ht
  have hn:(pairEndpoints t.pairs).Nodup:=
    (List.nodup_append.mp (actualRecordNodup _ (List.nodup_finRange n) t ht0)).2.1
  have hpair:∀i j,generatedSlotDecoration i (d i)=.send j→(i,j)∈t.pairs:=by
    intro i j h
    have hd:=hm i
    rw [h] at hd
    obtain ⟨k,hk,hkj⟩:=actualRecordSendIff _ _ i j hd
    subst k
    exact hk
  refine ⟨?_,?_,?_,?_⟩
  · intro i j h
    exact actualWickForwardPairs id _ (actualFinRangeSorted n) _ ht0 (i,j) (hpair i j h)
  · intro i j h
    rw [←hm j]
    exact actualRecordAccept (Function.Embedding.refl _) t.pairs hn i j (hpair i j h)
  · intro i k j hi hk
    have he:=actualPairEndpointUnique _ hn (i,j) (k,j) (hpair i j hi) (hpair k j hk)
      (Or.inr (Or.inr (Or.inr rfl)))
    exact congrArg Prod.fst he
  · intro j h
    have hd:=hm j
    rw [h] at hd
    obtain ⟨i,hi⟩:=actualRecordAcceptIff _ _ j hd
    exact ⟨i,by rw [←hm i]; exact actualRecordSend (Function.Embedding.refl _) t.pairs hn i j hi⟩

end XuGap.ActualOriginalWickReassemblyJan02
#print axioms XuGap.ActualOriginalWickReassemblyJan02.actualWickRealizes
