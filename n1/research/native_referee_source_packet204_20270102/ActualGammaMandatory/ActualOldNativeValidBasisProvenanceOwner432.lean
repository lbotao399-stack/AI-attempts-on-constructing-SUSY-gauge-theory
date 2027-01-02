import Mathlib
namespace Step17Source.Occupied.Marked
noncomputable section
variable {F : Type} [DecidableEq F]
local notation "Basis" => Finset F
-- Literal historical valid-basis recursion, with carrier generalized to F.
def actualOldValidBasisProvenance432 :
    Basis→List (Basis×Basis)→Prop
  | A,[]=>A=∅
  | A,(B,C)::bs=>Disjoint B C∧B∪C=A∧actualOldValidBasisProvenance432 C bs

theorem actualOldValidBasisProvenance_union432 (A:Basis)
    (bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs):
    (bs.map Prod.fst).foldr (·∪·) ∅=A:=by
  induction bs generalizing A with
  | nil=>simpa [actualOldValidBasisProvenance432] using hv.symm
  | cons bc bs ih=>
    rcases hv with ⟨hd,hu,ht⟩
    simpa [List.map_cons,ih bc.2 ht] using hu

private theorem actualOldProvenanceMemberSubset432 (l:List Basis)(B:Basis)(hb:B∈l):
    B⊆l.foldr (·∪·) ∅:=by
  induction l with
  | nil=>simp at hb
  | cons C cs ih=>
    rcases List.mem_cons.mp hb with rfl|hb
    · exact Finset.subset_union_left
    · exact (ih hb).trans Finset.subset_union_right

theorem actualOldValidBasisProvenance_disjoint432 (A:Basis)
    (bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs):
    (bs.map Prod.fst).Pairwise Disjoint:=by
  induction bs generalizing A with
  | nil=>simp
  | cons bc bs ih=>
    rcases hv with ⟨hd,hu,ht⟩
    simp only [List.map_cons,List.pairwise_cons]
    refine ⟨?_,ih bc.2 ht⟩
    intro B hB
    apply Disjoint.mono_right _ hd
    rw [←actualOldValidBasisProvenance_union432 bc.2 bs ht]
    exact actualOldProvenanceMemberSubset432 _ _ hB

theorem actualOldProvenanceOwnerExists432 (A:Basis)
    (bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)(a:↥A):
    ∃i:Fin bs.length,a.val∈(bs.get i).1:=by
  induction bs generalizing A with
  | nil=>simp [actualOldValidBasisProvenance432] at hv
         exact False.elim (by simpa [hv] using a.property)
  | cons b bs ih=>
    rcases hv with ⟨hd,hu,ht⟩
    have ha:a.val ∈ b.1∪b.2:=hu.symm ▸ a.property
    rcases Finset.mem_union.mp ha with ha|ha
    · exact ⟨0,ha⟩
    · obtain ⟨i,hi⟩:=ih b.2 ht ⟨a.val,ha⟩
      exact ⟨i.succ,by simpa using hi⟩

def actualOldProvenanceOwner432 (A:Basis)
    (bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)(a:↥A):Fin bs.length:=
  Classical.choose (actualOldProvenanceOwnerExists432 A bs hv a)

theorem actualOldProvenanceOwnerMem432 (A:Basis)
    (bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)(a:↥A):
    a.val ∈ (bs.get (actualOldProvenanceOwner432 A bs hv a)).1:=
  Classical.choose_spec (actualOldProvenanceOwnerExists432 A bs hv a)

theorem actualOldProvenanceOwnerUnique432 (A:Basis)
    (bs:List (Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)(a:↥A)
    (i:Fin bs.length)(hi:a.val∈(bs.get i).1):
    i=actualOldProvenanceOwner432 A bs hv a:=by
  let j:=actualOldProvenanceOwner432 A bs hv a
  have hj:a.val∈(bs.get j).1:=actualOldProvenanceOwnerMem432 A bs hv a
  let il:Fin (bs.map Prod.fst).length:=Fin.cast (by simp) i
  let jl:Fin (bs.map Prod.fst).length:=Fin.cast (by simp) j
  have hi':a.val∈(bs.map Prod.fst).get il:=by simpa [il] using hi
  have hj':a.val∈(bs.map Prod.fst).get jl:=by simpa [jl] using hj
  have hd:=actualOldValidBasisProvenance_disjoint432 A bs hv
  rcases lt_trichotomy il jl with h|h|h
  · exact False.elim (Finset.disjoint_left.mp (hd.rel_get_of_lt h) hi' hj')
  · have hh : (il : ℕ) = (jl : ℕ) := congrArg (fun i : Fin (bs.map Prod.fst).length => i.val) h
    exact Fin.ext (by simpa [il,jl,j] using hh)
  · exact False.elim (Finset.disjoint_left.mp (hd.rel_get_of_lt h) hj' hi')
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldValidBasisProvenance_union432
#print axioms Step17Source.Occupied.Marked.actualOldValidBasisProvenance_disjoint432
#print axioms Step17Source.Occupied.Marked.actualOldProvenanceOwnerMem432
#print axioms Step17Source.Occupied.Marked.actualOldProvenanceOwnerUnique432
