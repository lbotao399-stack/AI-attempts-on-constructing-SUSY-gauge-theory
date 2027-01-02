import ActualIntrinsicNativeGlobalOrderJan02
import ActualIntrinsicCompatibleFamilyFirstRowsJan02
import Mathlib.Data.Finset.Dedup

/-! The literal fixed pre-sector physical rank orders a concrete whole
selected gas bank and the union of its local first rows identically.
Rank need only be injective on the actual physical cutoff, not on an
infinite set of malformed physical labels. -/
namespace Step17Source.Occupied.IntrinsicStageJan02
noncomputable section
variable {Key Label Basis Mark:Type*}
 [DecidableEq Key][DecidableEq Label][DecidableEq Basis][DecidableEq Mark]
variable (R:Finset Key)
local notation "rank"=>actualPhysicalRank R

theorem actualIntrinsicFixedRankListUniqueJan02(l l':List Key)
    (hn:l.Nodup)(hn':l'.Nodup)
    (hR:∀k∈l,k∈R)(hR':∀k∈l',k∈R)
    (hs:l.Pairwise (fun a b=>rank a≤rank b))
    (hs':l'.Pairwise (fun a b=>rank a≤rank b))
    (he:l.toFinset=l'.toFinset):l=l':=by
  let rel:=fun a b:Key=>(a∈R∧b∈R∧rank a≤rank b)∨a=b
  letI : Std.Antisymm rel:=⟨by
    intro a b hab hba
    rcases hab with hab|he
    · rcases hba with hba|he
      · exact actualPhysicalRankInjOn R hab.1 hab.2.1
          (le_antisymm hab.2.2 hba.2.2)
      · exact he.symm
    · exact he⟩
  have hP:l.Pairwise rel:=by
    apply List.Pairwise.imp_of_mem _ hs
    intro a b ha hb hab
    exact Or.inl ⟨hR a ha,hR b hb,hab⟩
  have hP':l'.Pairwise rel:=by
    apply List.Pairwise.imp_of_mem _ hs'
    intro a b ha hb hab
    exact Or.inl ⟨hR' a ha,hR' b hb,hab⟩
  exact List.Perm.eq_of_pairwise' hP hP' (List.perm_of_nodup_nodup_toFinset_eq hn hn' he)

local notation "Row"=>Key×List (Option (Key×Finset Basis×Finset Mark))
variable (family:Finset Label)(rows:Label→List Row)
local notation "first"=>actualIntrinsicFamilyFirstRowsJan02 family rows rank

theorem actualIntrinsicFamilyFirstRankSortedJan02:
    (first.map Prod.fst).Pairwise (fun a b=>rank a≤rank b):=by
  have h:first.Pairwise (fun a b=>rank a.1≤rank b.1):=by
    unfold actualIntrinsicFamilyFirstRowsJan02
    let rel:=fun a b:Row=>rank a.1≤rank b.1
    letI : Std.Total rel:=⟨fun a b=>le_total (rank a.1) (rank b.1)⟩
    letI : IsTrans Row rel:=⟨fun _ _ _ h₁ h₂=>le_trans h₁ h₂⟩
    exact List.pairwise_mergeSort' rel _
  exact h.map _ (fun _ _ h=>h)

end
end Step17Source.Occupied.IntrinsicStageJan02
