import ActualEmittedCrossRestoreSupportJan02
import ActualOldEmittedNextFinalFlagHistory432
import ActualEmittedLocalAuxiliaryFiberJan02

/-! Local immutable prior-emission carrier. A static physical
leaf has support, flags and ordered actual mark groups; only
its already integrated exterior coefficient varies. A leaf
may have zero value at a failed *local* presence event; no
outside global admissibility indicator is introduced. Use the
original connected/restore banks on these same static shapes. 
Source candidate: actual leaf constructor and locality are
provided by the direct previous physical compiler. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Site Label Mark Out:Type*}
 [DecidableEq Site][Fintype Label][DecidableEq Label]
 [Fintype Mark][LinearOrder Mark][Fintype Out][LinearOrder Out]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Ext" => CoeffExt (Out:=Out)
local notation "Bank" => ExternalBank (ExtLabel:=Mark)(Out:=Out)
local notation "Activity" => ActualIntegratedFullActivity
  (Site:=Site)(ExtLabel:=Mark)(Out:=Out)

structure ActualIntrinsicEmittedLeafJan02 where
  X:Finset Site
  D:Finset Site
  markedInput:List (Finset Mark)
  markedNonempty:∀I∈markedInput,I.Nonempty
  markedDisjoint:markedInput.Pairwise Disjoint
  held:Finset (Link N.val)

variable (S:Label→ActualIntrinsicEmittedLeafJan02 (N:=N)(Site:=Site)(Mark:=Mark))
variable (v:Config N.val→Label→Ext)

def actualIntrinsicPhysicalActivityJan02(U:Config N.val)(l:Label):Activity where
  X:=(S l).X
  D:=(S l).D
  markedInput:=(S l).markedInput
  markedNonempty:=(S l).markedNonempty
  markedDisjoint:=(S l).markedDisjoint
  value:=v U l

/-- All actual local finite outputs agree when their complete
prior physical held reads agree. This is the previous raw
coefficient induction assertion on immutable emitted leaves. -/
def ActualIntrinsicLeafLocalJan02:Prop:=
  ∀U U' l,(∀e∈(S l).held,U e=U' e)→v U l=v U' l

/-- The only labels needed for this numbered completed
connected record are its actual leaves, not ambient possible
activities or all previous globally selected supports. -/
def actualIntrinsicRegularHeldJan02{H:ℕ}(U:Config N.val)
    (a:ActualFullRegularTuple (actualIntrinsicPhysicalActivityJan02 S v U) H):
    Finset (Link N.val):=
  Finset.univ.biUnion (fun i:Fin a.1.val=>(S (a.2 i).1).held)

theorem actualIntrinsicRegularReplayJan02
    (hv:ActualIntrinsicLeafLocalJan02 S v)(odd:Mark→Bool)
    {H:ℕ}(U U':Config N.val)
    (a:ActualFullRegularTuple (actualIntrinsicPhysicalActivityJan02 S v U) H)
    (h:∀e∈actualIntrinsicRegularHeldJan02 S v U a,U e=U' e):
    actualFullRegularTupleBank (actualIntrinsicPhysicalActivityJan02 S v U) odd a=
      actualFullRegularTupleBank (actualIntrinsicPhysicalActivityJan02 S v U') odd a:=by
  apply actualCrossRegularTupleBankJan02
  · rfl
  · intro i
    rfl
  · intro i
    unfold ActualIntegratedFullActivity.bank
    have he:=hv U U' (a.2 i).1 (fun e he=>h e (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,he⟩))
    simp [actualIntrinsicPhysicalActivityJan02,ActualIntegratedFullActivity.labels,he]

/-- The genuine restored K record reads only its selected
flagged leaves and positive-multiplicity omitted tuples.
The old record already includes true final flags; no new
global Bad coverage is placed inside this local coefficient. -/
def actualIntrinsicRestoredHeldJan02 {H:ℕ}(U:Config N.val)(F:Finset Label)
    (m:actualFullOmittedRegular (actualIntrinsicPhysicalActivityJan02 S v U) F
      (H:=H)→ℕ):Finset (Link N.val):=
  ((actualSelectedFlaggedRoster
    (actualFullActivityShape (actualIntrinsicPhysicalActivityJan02 S v U)) F).biUnion
      (fun l=>(S l).held)) ∪
  ((Finset.univ.filter fun a=>m a≠0).biUnion
      (fun a=>actualIntrinsicRegularHeldJan02 S v U a.val))

/-- Active corrections alone are needed for locality; outside
multiplicity zero contributes the empty list exactly.
Same static leaf/tuple shape makes the omitted tuple type
definitionally independent of U. -/
theorem actualIntrinsicRestoredReplayJan02
    (hv:ActualIntrinsicLeafLocalJan02 S v)(odd:Mark→Bool)
    {H:ℕ}(U U':Config N.val)(F:Finset Label)
    (m:actualFullOmittedRegular (actualIntrinsicPhysicalActivityJan02 S v U) F
      (H:=H)→ℕ)
    (h:∀e∈actualIntrinsicRestoredHeldJan02 S v U F m,U e=U' e):
    actualFullRestoredPackingBank (actualIntrinsicPhysicalActivityJan02 S v U) F odd m=
      actualFullRestoredPackingBank (actualIntrinsicPhysicalActivityJan02 S v U') F odd m:=by
  classical
  funext I
  unfold actualFullRestoredPackingBank
  congr 1
  congr 1
  · apply List.map_congr_left
    intro l hl
    have he:=hv U U' l (fun e he=>h e (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨l, List.mem_toFinset.mpr hl,he⟩)))
    unfold ActualIntegratedFullActivity.bank
    simp [actualIntrinsicPhysicalActivityJan02,ActualIntegratedFullActivity.labels,he]
  · congr 1
    funext i
    let a:= (Fintype.equivFin (actualFullOmittedRegular
      (actualIntrinsicPhysicalActivityJan02 S v U) F (H:=H))).symm i
    change List.replicate (m a) (actualFullCorrectionCopy
      (actualIntrinsicPhysicalActivityJan02 S v U) F odd a)=
      List.replicate (m a) (actualFullCorrectionCopy
        (actualIntrinsicPhysicalActivityJan02 S v U') F odd a)
    by_cases hz:m a=0
    · simp [hz]
    · congr 1
      funext I
      unfold actualFullCorrectionCopy
      rw [actualIntrinsicRegularReplayJan02 S v hv odd U U' a.val
        (fun e he=>h e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,he⟩))))]

end
end Step17Source.Occupied.Marked
