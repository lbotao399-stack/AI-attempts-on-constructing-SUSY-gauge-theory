import ActualOldSelectedComponentInheritedRoleProjection432
import ActualIntrinsicOriginalIdentityRegionJan02

/-! Actual completion of a standalone canonical leaf by the
missing outside mandatory B owners, on the SAME selected seed
geometry (the canonical seed completion already retains all
actual Bad(V)). All E/post multiplicities, K and O remain the
actual fixed local ones. The extra keys have no inherited first
record, no numbered exponent, no independent source choice.
Their original region identity supplies no raw letters.
Source candidate, not full assembled global admission. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {G E Seed K Optional:Type*}[Fintype G][DecidableEq G]
  [Fintype E][DecidableEq E][DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (D SLog:PathMatrix G G)
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:G,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀i:G,Fintype (SLog.Path i i):=fun i=>SLog.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (mult:ActualStageExponentKey D SLog E→ℕ)
variable (B B':Finset Seed)(Kset:Finset K)(O:Finset Optional)(hB:B⊆B')
local notation "KL"=>ActualSelectedGasKey (actualOccupiedSelectedBank mult B Kset O)
local notation "KG"=>ActualSelectedGasKey (actualOccupiedSelectedBank mult B' Kset O)
local notation "RL"=>actualOldComponentInheritedRole432 D SLog mult B Kset O
local notation "RG"=>actualOldComponentInheritedRole432 D SLog mult B' Kset O

/-- Actual key inclusion, changing ONLY the mandatory B roster. -/
def actualStandaloneCompletionKeyJan02:KL↪KG where
  toFun k:=⟨k.val,by
    have hk:=k.property
    unfold actualOccupiedSelectedBank actualGasSelectedBank at hk ⊢
    rcases Finset.mem_union.mp hk with hk|hk
    · apply Finset.mem_union_left
      obtain ⟨o,ho,rfl⟩:=Finset.mem_image.mp hk
      exact Finset.mem_image.mpr ⟨o,hB ho,rfl⟩
    · exact Finset.mem_union_right _ hk⟩
  inj' i j h:=Subtype.ext (congrArg Subtype.val h)

local notation "e"=>actualStandaloneCompletionKeyJan02 D SLog mult B B' Kset O hB
local instance : DecidablePred (fun k:KG=>k∈Set.range e):=Classical.decPred _

theorem actualStandaloneCompletionOutsideKeyJan02(k:KG)(hk:k∉Set.range e):
    ∃o∈B',o∉B∧k.val=.inl o:=by
  classical
  have hm:=k.property
  unfold actualOccupiedSelectedBank actualGasSelectedBank at hm
  rcases Finset.mem_union.mp hm with hm|hm
  · obtain ⟨o,ho,he⟩:=Finset.mem_image.mp hm
    refine ⟨o,ho,?_,he.symm⟩
    intro hb
    let i:KL:=⟨.inl o,by
      unfold actualOccupiedSelectedBank actualGasSelectedBank
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨o,hb,rfl⟩)⟩
    exact hk ⟨i,Subtype.ext he⟩
  · let i:KL:=⟨k.val,by
      unfold actualOccupiedSelectedBank actualGasSelectedBank
      exact Finset.mem_union_right _ hm⟩
    exact False.elim (hk ⟨i,Subtype.ext rfl⟩)

theorem actualStandaloneCompletionRoleJan02(k:KL):RG (e k)=RL k:=by
  unfold actualOldComponentInheritedRole432
  rfl

/-- No first basis or marked occurrence is supplied for an
outside mandatory owner. The original role projection is
NONE, not a new copy with zero numerical value. -/
theorem actualStandaloneCompletionOutsideRoleJan02(k:KG)(hk:k∉Set.range e):RG k=none:=by
  obtain ⟨o,_,_,he⟩:=actualStandaloneCompletionOutsideKeyJan02 D SLog mult B B' Kset O hB k hk
  simp [actualOldComponentInheritedRole432,he]

/-- Complete original numbered inherited list unchanged
when actual fixed-rank global order restricts to the
local order. No new ordinals, basis or marked slots. -/
theorem actualStandaloneCompletionRoleListJan02(ks:List KG)(ls:List KL)
    (horder:ks.filter (fun k=>decide (k∈Set.range e))=ls.map e):
    ks.filterMap RG=ls.filterMap RL:=by
  classical
  have hm:∀ks:List KG,(ks.filter (fun k=>decide (k∈Set.range e))).filterMap RG=ks.filterMap RG:=by
    intro ks
    induction ks with
    | nil=>rfl
    | cons k ks ih=>
      by_cases h:k∈Set.range e
      · simp [h,ih]
      · simp [h,ih,actualStandaloneCompletionOutsideRoleJan02 D SLog mult B B' Kset O hB k h]
  rw [←hm,horder,List.filterMap_map]
  apply congrArg (fun f=>ls.filterMap f)
  funext k
  exact actualStandaloneCompletionRoleJan02 D SLog mult B B' Kset O hB k
end
end Step17Source.Occupied.Marked
