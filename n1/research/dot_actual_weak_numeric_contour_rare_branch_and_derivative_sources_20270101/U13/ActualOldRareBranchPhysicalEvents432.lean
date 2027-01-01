import B7ActualOldOneUsedRareChosenExtra432

/-! The actual one-cs provenance branch's two separate rare
representative rosters: current background/default and
chosen old E companion. Numerical occurrence products stay
in their original factors. Only distinct physical tail events
are merged for the positive scalar price. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I RR O E:Type}[Fintype I][DecidableEq I][Fintype RR]
  [Fintype O][Fintype E]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
local notation "Used"=>A.used
variable (R:ActualOldRareSelectedRead432 A (O:=O))
variable (S:ActualOldRareSelectedRead432 A (O:=E))

def actualOldRareBranchEventUnion432:Finset (Link N.val):=
  actualOldRareChosenEventRoster432 R∪actualOldRareChosenEventRoster432 S

theorem actualOldRareBranchEventUnionMem432(e:Link N.val):
    e∈actualOldRareBranchEventUnion432 A R S↔
      (∃o:O,actualOldRareChosenPhysical432 R o=e)∨
      (∃q:E,actualOldRareChosenPhysical432 S q=e):=by
  classical
  simp [actualOldRareBranchEventUnion432,actualOldRareChosenEventRoster432]

theorem actualOldRareBranchChosenComplete432(e:Link N.val)
    (he:e∈actualOldRareBranchEventUnion432 A R S)(i:I)(hi:(A.w.loc i).1=e):
    i∈Used:=by
  rcases (actualOldRareBranchEventUnionMem432 A R S e).mp he with ⟨o,ho⟩|⟨q,hq⟩
  · apply R.complete o e _ i hi
    rw [←ho]
    exact List.get_mem _
  · apply S.complete q e _ i hi
    rw [←hq]
    exact List.get_mem _

def actualOldRareBranchEvent432(threshold:ℝ)(z:Used→ℝ):Prop:=
  ∀e∈actualOldRareBranchEventUnion432 A R S,
    threshold≤actualOldOccupiedUsedNoiseRadius432 A z e

theorem actualOldRareBranchEvent_iff432(threshold:ℝ)(z:Used→ℝ):
    actualOldRareBranchEvent432 A R S threshold z↔
      (∀o:O,threshold≤actualOldOccupiedUsedNoiseRadius432 A z (actualOldRareChosenPhysical432 R o))∧
      (∀q:E,threshold≤actualOldOccupiedUsedNoiseRadius432 A z (actualOldRareChosenPhysical432 S q)):=by
  constructor
  · intro h;exact ⟨fun o=>h _ ((actualOldRareBranchEventUnionMem432 A R S _).mpr (Or.inl ⟨o,rfl⟩)),
      fun q=>h _ ((actualOldRareBranchEventUnionMem432 A R S _).mpr (Or.inr ⟨q,rfl⟩))⟩
  · intro h e he
    rcases (actualOldRareBranchEventUnionMem432 A R S e).mp he with ⟨o,rfl⟩|⟨q,rfl⟩
    · exact h.1 o
    · exact h.2 q

/-- The distinct physical price event may not be duplicated
when a background occurrence and an E-copy choose the same
link. Both numerical variants remain unchanged. -/
theorem actualOldRareBranchEventOfNonzero432(threshold:ℝ)(z:Used→ℝ)
    (χ:Link N.val→ℝ→ℝ)
    (hPlateauR:∀o:O,∀e∈R.args o,actualOldOccupiedUsedNoiseRadius432 A z e<threshold→
      actualOldRareProfile432 A χ z e=1)
    (hPlateauS:∀q:E,∀e∈S.args q,actualOldOccupiedUsedNoiseRadius432 A z e<threshold→
      actualOldRareProfile432 A χ z e=1)
    (hR:∀o:O,actualOldRareChosenVariant432 A R χ z o≠0)
    (hS:∀q:E,actualOldRareChosenVariant432 A S χ z q≠0):
    actualOldRareBranchEvent432 A R S threshold z:=by
  apply (actualOldRareBranchEvent_iff432 A R S threshold z).mpr
  exact ⟨fun o=>le_of_not_gt (fun h=>hR o
      (actualOldRareChosenVariantZero432 A R χ z o threshold (hPlateauR o) h)),
    fun q=>le_of_not_gt (fun h=>hS q
      (actualOldRareChosenVariantZero432 A S χ z q threshold (hPlateauS q) h))⟩

/-- Any positive-threshold live event has at least one true
active coordinate on the designated physical link. The
actual standardized Z radius is zero on inactive links. -/
theorem actualOldRareBranchLiveHasCoordinate432(threshold:ℝ)(ht:0<threshold)(z:Used→ℝ)
    (h:actualOldRareBranchEvent432 A R S threshold z)
    (e:Link N.val)(he:e∈actualOldRareBranchEventUnion432 A R S):
    ∃i:Used,(A.w.loc i.val).1=e:=by
  by_contra! hn
  have hz:actualOldOccupiedUsedNoiseRadius432 A z e=0:=by
    unfold actualOldOccupiedUsedNoiseRadius432
    simp [hn]
  linarith [h e he]

end Step17Source.Occupied.Marked
