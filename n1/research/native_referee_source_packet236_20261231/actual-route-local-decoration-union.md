# Exact local-to-global chosen decoration reconstruction after actual local-record union

Source-only Lean candidate completing the decoration bridge after `actualLocalRecordsUnion` in /agent_notes/lattice/B1-ActualRouteRestrictedWick432-source-dec31.md. No environment/replay. Actual finite local records are independently in actualWickRecords on filtered original input lists. Global union theorem constructs unique actual record/sign. The following leaf shows global matching equation from independent local matches and actual no-cross pair geometry, not merely a globally matched premise. This uses precise strict record endpoint/source lemmas.

```lean
namespace Step17Source.Occupied.Marked.ActualRouteRestrictedWick432
open XuGap.MagneticGrid
open XuGap.ActualWickOrderedRecords851 XuGap.ActualWickRecordCoverage851
  XuGap.ActualWickRecordDecoration851 XuGap.ActualWickUniqueness851
  XuGap.ActualRecordPathAssignments851 XuGap.ActualWickGeneratedBase851
noncomputable section
variable {A C : Type*} [LinearOrder A] [DecidableEq C]

/-- Filtering literal global pair list by sender owner preserves the
decoration of every slot in that fiber, when actual pairs are internal.
Both nodup endpoint facts come from genuine actual recursive records. -/
theorem routeDecoration_filter
    (owner : A → C) (c : C) (ps qs : List (A×A)) (i : A)
    (hi : owner i = c) (hq : qs = onlyOwnerPairs owner c ps)
    (hInternal : ∀p ∈ ps, owner p.1 = owner p.2)
    (hps : (pairEndpoints ps).Nodup) (hqs : (pairEndpoints qs).Nodup) :
    actualRecordDecoration (Function.Embedding.refl A) qs i =
      actualRecordDecoration (Function.Embedding.refl A) ps i := by
  classical
  cases he : actualRecordDecoration (Function.Embedding.refl A) ps i with
  | openSlot =>
    have h1 : ¬∃ j, (i,j) ∈ ps := by
      rintro ⟨j,hj⟩
      have hd := actualRecordSend (Function.Embedding.refl A) ps hps i j hj
      rw [he] at hd
      contradiction
    have h2 : ¬∃ j, (j,i) ∈ ps := by
      rintro ⟨j,hj⟩
      have hd := actualRecordAccept (Function.Embedding.refl A) ps hps j i hj
      rw [he] at hd
      contradiction
    have h1' : ¬∃ j, (i,j) ∈ qs := by
      rintro ⟨j,hj⟩
      rw [hq] at hj
      exact h1 ⟨j,(List.mem_filter.mp hj).1⟩
    have h2' : ¬∃ j, (j,i) ∈ qs := by
      rintro ⟨j,hj⟩
      rw [hq] at hj
      exact h2 ⟨j,(List.mem_filter.mp hj).1⟩
    simp [actualRecordDecoration,h1',h2']
  | send j =>
    obtain ⟨k,hk,hkj⟩ := actualRecordSendIff (Function.Embedding.refl A) ps i j he
    have e : k=j := hkj
    subst k
    have hb : (i,j) ∈ qs := by
      rw [hq]
      simp [onlyOwnerPairs,hk,hi]
    exact actualRecordSend (Function.Embedding.refl A) qs hqs i j hb
  | accept =>
    obtain ⟨j,hj⟩ := actualRecordAcceptIff (Function.Embedding.refl A) ps i he
    have hjc : owner j = c := (hInternal (j,i) hj).trans hi
    have hb : (j,i) ∈ qs := by
      rw [hq]
      simp [onlyOwnerPairs,hj,hjc]
    exact actualRecordAccept (Function.Embedding.refl A) qs hqs j i hb

/-- Every pair from the assembled genuine actual local records is internal.
No independent graph assumption: both endpoints belong to the same actual
filtered input roster by actualWickRecordSlots. -/
theorem actualLocalUnion_internal
    (owner : A → C) (w : List A) (R : C → WickRecord A)
    (hR : ∀c, R c ∈ actualWickRecords (onlyOwner owner c w))
    (t : WickRecord A)
    (hLocal : ∀c, onlyOwnerPairs owner c t.pairs = (R c).pairs) :
    ∀p ∈ t.pairs, owner p.1 = owner p.2 := by
  intro p hp
  have hmem : p ∈ onlyOwnerPairs owner (owner p.1) t.pairs := by
    simp [onlyOwnerPairs,hp]
  rw [hLocal (owner p.1)] at hmem
  have h2 : p.2 ∈ pairEndpoints (R (owner p.1)).pairs :=
    (actualPairEndpointMem p (R (owner p.1)).pairs hmem).2
  have hs : p.2 ∈ recordSlots (R (owner p.1)) :=
    List.mem_append_right _ h2
  have hw : p.2 ∈ onlyOwner owner (owner p.1) w :=
    (actualWickRecordSlots _ _ (hR (owner p.1))).mem_iff.mp hs
  have hc : owner p.2 = owner p.1 := by
    have he := (List.mem_filter.mp (show p.2 ∈ w.filter (fun i => decide (owner i = owner p.1)) from hw)).2
    simpa using he
  exact hc.symm

section ActualChoice
variable {n : ℕ} {O : Fin n→Type} [∀i,Fintype (O i)]
variable {P : (i:Fin n)→Fin n→Type} [∀i j,Fintype (P i j)]
local notation "Choice" => SlotChoice (O:=O) (P:=P)

/-- The actual chosen global route recovered from independently valid local
records and literal local path assignments. Local values can be defined on
different selected charts only AFTER this exact combinatorial merge.
No global matched-record existence premise. -/
theorem actualLocalChoices_generate
    (owner : Fin n→C) (R : C→WickRecord (Fin n))
    (hR : ∀c, R c ∈ actualWickRecords (onlyOwner owner c (List.finRange n)))
    (d : ∀ c : C, ∀ i : {i : Fin n // owner i = c}, Choice i.1)
    (hmatch : ∀c i, actualRecordDecoration (Function.Embedding.refl (Fin n))
      (R c).pairs i.1 = generatedSlotDecoration i.1 (d c i)) :
    ∃ t : WickRecord (Fin n), t ∈ actualOrderedRecordRoster n ∧
      generatedMatch t (fun i => d (owner i) ⟨i,rfl⟩) ∧
      (∀c, onlyOwner owner c t.opens = (R c).opens ∧
        onlyOwnerPairs owner c t.pairs = (R c).pairs) := by
  classical
  obtain ⟨t,ht,hLocal⟩ := actualLocalRecordsUnion owner (List.finRange n)
    (actualFinRangeSorted n) R hR
  refine ⟨t,by simpa [actualOrderedRecordRoster] using ht,?_,hLocal⟩
  have hInternal := actualLocalUnion_internal owner (List.finRange n) R hR t
    (fun c => (hLocal c).2)
  have htN : (pairEndpoints t.pairs).Nodup :=
    (List.nodup_append.mp (actualRecordNodup _ (List.nodup_finRange n) t ht)).2.1
  unfold generatedMatch
  intro i
  have hwordN : (onlyOwner owner (owner i) (List.finRange n)).Nodup :=
    (List.nodup_finRange n).sublist List.filter_sublist
  have hRN : (pairEndpoints (R (owner i)).pairs).Nodup :=
    (List.nodup_append.mp (actualRecordNodup _ hwordN _ (hR (owner i)))).2.1
  rw [← routeDecoration_filter owner (owner i) t.pairs (R (owner i)).pairs i rfl
    (hLocal (owner i)).2.symm hInternal htN hRN]
  exact hmatch (owner i) ⟨i,rfl⟩

/-- If desired, return the actual ChosenRoute rather than an existential.
The chosen sign and order are fixed by the strict global record uniqueness;
the local choices retain their literal original indices. -/
noncomputable def actualLocalChosenRoute
    (owner : Fin n→C) (R : C→WickRecord (Fin n))
    (hR : ∀c, R c ∈ actualWickRecords (onlyOwner owner c (List.finRange n)))
    (d : ∀ c : C, ∀ i : {i : Fin n // owner i = c}, Choice i.1)
    (hmatch : ∀c i, actualRecordDecoration (Function.Embedding.refl (Fin n))
      (R c).pairs i.1 = generatedSlotDecoration i.1 (d c i)) :
    ChosenRoute O P := by
  let h := actualLocalChoices_generate owner R hR d hmatch
  exact ⟨Classical.choose h, fun i=>d (owner i) ⟨i,rfl⟩,
    (Classical.choose_spec h).1,(Classical.choose_spec h).2.1⟩

end ActualChoice
end
end Step17Source.Occupied.Marked.ActualRouteRestrictedWick432
```

Proofreading notes: in actualLocalUnion_internal, if `actualWickRecordSlots` implicit w/t arguments cannot infer, use explicit `(actualWickRecordSlots (onlyOwner owner (owner p.1) w) (R (owner p.1)) (hR (owner p.1))).mem_iff.mp hs`; previous strict file uses `actualWickRecordSlots w t ht` (three args). In hwordN, source List.Nodup.sublist direction may be `List.filter_sublist.nodup (List.nodup_finRange n)`; alternatively use pairwise of finRange then .sublist and .imp ne_of_lt. This is tactic-level uncertainty only. In routeDecoration_filter, cases he rewrites RHS automatically; if goal remains unrewritten, end each branch `simpa [he]` using supplied actualRecordSend/Accept. Actual route path choices assembled by same original indices; global sign and order from actualWickRecords, not product of independent local Wick signs. Combined chosen route has actual no-cross graph support automatically from its original send joins; the inverse local gas geometry still needs true complete disjoint supports and stable raw B/K/optional keys. No native replay.