import ActualOldChronologicalInheritedPreSum432
import ActualChronologicalConnectedFullBank432

/-! Actual selected external subset chain retains the number of
nonempty MARKED INPUT OCCURRENCENCES before original connected
log/restore. External cardinal can be much larger than this
count. No aggregation of different chains merely by union I. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {Mark:Type}[Fintype Mark][LinearOrder Mark]

def actualOldValidSubsetChain432:
    Finset Mark→List (Finset Mark×Finset Mark)→Prop
  | S,[]=>S=∅
  | S,(I,J)::cs=>Disjoint I J ∧ I∪J=S ∧ actualOldValidSubsetChain432 J cs

def actualOldMarkedInputGroups432:
    List (Finset Mark×Finset Mark)→List (Finset Mark)
  | []=>[]
  | (I,J)::cs=>if I=∅ then actualOldMarkedInputGroups432 cs
    else I::actualOldMarkedInputGroups432 cs

theorem actualOldMarkedInputGroups_nonempty432
    (cs:List (Finset Mark×Finset Mark)):
    ∀I∈actualOldMarkedInputGroups432 cs,I.Nonempty:=by
  induction cs with
  | nil=>simp [actualOldMarkedInputGroups432]
  | cons h cs ih=>
    rcases h with ⟨I,J⟩
    by_cases h:I=∅
    · simpa [actualOldMarkedInputGroups432,h] using ih
    · simp only [actualOldMarkedInputGroups432,if_neg h]
      intro K hK
      rcases List.mem_cons.mp hK with he|he
      · subst K
        exact Finset.nonempty_iff_ne_empty.mpr h
      · exact ih K he

theorem actualOldMarkedInputGroups_union432
    (S:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (h:actualOldValidSubsetChain432 S cs):
    (actualOldMarkedInputGroups432 cs).foldr (·∪·) ∅=S:=by
  induction cs generalizing S with
  | nil=>simpa [actualOldMarkedInputGroups432,actualOldValidSubsetChain432] using h.symm
  | cons u cs ih=>
    rcases u with ⟨I,J⟩
    rcases h with ⟨hd,hu,hv⟩
    by_cases h0:I=∅
    · simp only [actualOldMarkedInputGroups432,if_pos h0,ih J hv]
      simpa [h0] using hu
    · simp only [actualOldMarkedInputGroups432,if_neg h0,List.foldr_cons,ih J hv]
      exact hu

private theorem actualOldGroupContainedInUnion432
    (l:List (Finset Mark))(I:Finset Mark)(hi:I∈l):I⊆l.foldr (·∪·) ∅:=by
  induction l with
  | nil=>simp at hi
  | cons J js ih=>
    rcases List.mem_cons.mp hi with rfl|hh
    · exact Finset.subset_union_left
    · exact (ih hh).trans Finset.subset_union_right

theorem actualOldMarkedInputGroups_disjoint432
    (S:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (h:actualOldValidSubsetChain432 S cs):
    (actualOldMarkedInputGroups432 cs).Pairwise Disjoint:=by
  induction cs generalizing S with
  | nil=>simp [actualOldMarkedInputGroups432]
  | cons u cs ih=>
    rcases u with ⟨I,J⟩
    rcases h with ⟨hd,hu,hv⟩
    by_cases h0:I=∅
    · simpa [actualOldMarkedInputGroups432,h0] using ih J hv
    · simp only [actualOldMarkedInputGroups432,if_neg h0,List.pairwise_cons]
      refine ⟨?_,ih J hv⟩
      intro K hk
      apply Disjoint.mono_right _ hd
      rw [←actualOldMarkedInputGroups_union432 J cs hv]
      exact actualOldGroupContainedInUnion432 _ _ hk

/-- The literal finite subset chain roster has exact length
and no duplicate full numbered choice; equal first subsets
at different physical occurrences are not collapsed. -/
theorem actualOldSubsetChainRoster_length432
    (r:ℕ)(cs:List (Finset Mark×Finset Mark))
    (h:cs∈actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) r):
    cs.length=r:=by
  induction r generalizing cs with
  | zero=>simpa [actualOldChronologicalInheritedChoiceRoster432] using h
  | succ r ih=>
    simp only [actualOldChronologicalInheritedChoiceRoster432,List.mem_flatMap,List.mem_map] at h
    obtain ⟨ij,_,c,hc,rfl⟩:=h
    simp [ih c hc]

theorem actualOldSubsetChainRoster_nodup432 (r:ℕ):
    (actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) r).Nodup:=by
  induction r with
  | zero=>simp [actualOldChronologicalInheritedChoiceRoster432]
  | succ r ih=>
    rw [actualOldChronologicalInheritedChoiceRoster432,List.nodup_flatMap]
    refine ⟨?_,?_⟩
    · intro ij _
      exact ih.map (fun _ _ h=>(List.cons.inj h).2)
    · apply (Finset.nodup_toList (s:=(Finset.univ:Finset (Finset Mark×Finset Mark)))).imp_of_mem
      intro a b _ _ hne q ha hb
      obtain ⟨u,hu,hea⟩:=List.mem_map.mp ha
      obtain ⟨v,hv,heb⟩:=List.mem_map.mp hb
      exact hne (List.cons.inj (hea.trans heb.symm)).1

/-- The chosen subset recursion itself is zero for invalid
chains. This is exact original disjoint/Koszul selection,
not a test of numerical coefficient vanishing. -/
theorem actualOldInvalidSubsetChain_zero432 {N:ℕ+}
    [LinearOrder (SignedSlot (Slot N.val))]
    (odd:Mark→Bool)(w:List (Finset Mark→OldInheritedExt432 N.val))
    (S:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (hn:cs.length=w.length)(h:¬actualOldValidSubsetChain432 S cs):
    actualOldChronologicalInheritedChoice432 odd w S cs=0:=by
  induction w generalizing S cs with
  | nil=>
    have he:cs=[]:=List.length_eq_zero.mp (by simpa using hn)
    subst cs
    have hn0:S≠∅:=h
    simp [actualOldChronologicalInheritedChoice432,hn0]
  | cons F w ih=>
    cases cs with
    | nil=>simp at hn
    | cons u cs=>
      rcases u with ⟨I,J⟩
      have hc:cs.length=w.length:=by simpa using hn
      by_cases hv:Disjoint I J ∧ I∪J=S
      · have ht:¬actualOldValidSubsetChain432 J cs:=fun htail=>h ⟨hv.1,hv.2,htail⟩
        simp [actualOldChronologicalInheritedChoice432,hv,ih J cs hc ht]
      · simp [actualOldChronologicalInheritedChoice432,hv]

/-- True integrated component record for one fixed valid
original group chain. It keeps exactly those prior marked
input occurrences, their actual label union, complete physical
support X and literal selected flag support D. -/
def actualOldSelectedIntegratedActivity432
    {Site Out:Type}[LinearOrder Out][Fintype Out]
    (X D:Finset Site)(I:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (h:actualOldValidSubsetChain432 I cs)
    (V:CoeffExt (Out:=Out)):
    ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=Mark)(Out:=Out) where
  X:=X
  D:=D
  markedInput:=actualOldMarkedInputGroups432 cs
  markedNonempty:=actualOldMarkedInputGroups_nonempty432 cs
  markedDisjoint:=actualOldMarkedInputGroups_disjoint432 I cs h
  value:=V

theorem actualOldSelectedIntegratedActivity_labels432
    {Site Out:Type}[LinearOrder Out][Fintype Out]
    (X D:Finset Site)(I:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (h:actualOldValidSubsetChain432 I cs)(V:CoeffExt (Out:=Out)):
    (actualOldSelectedIntegratedActivity432 X D I cs h V).labels=I:=
  actualOldMarkedInputGroups_union432 I cs h

end
end Step17Source.Occupied.Marked
