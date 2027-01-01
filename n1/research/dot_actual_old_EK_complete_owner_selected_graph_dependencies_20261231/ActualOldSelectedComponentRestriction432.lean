import ActualOldCompleteProjectedOccurrenceGraph432

/-! Actual original selected E/optional/K and ordered comparison
roster restriction to a complete physical support component.
The keys are true selected numbered E, selected optional scalar,
selected original K owner, and original comparison position.
Additional actual raw/Wick/graph/log/ratio/guard occurrence
rows enter the SAME graph, not separately normalized components.
No filtered comparison reordering or duplicated E copy. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualRepairReferenceCell851 XuGap.ActualGeneratedSeedGeometry851 XuGap
open Step17Source.Occupied.HardTwo
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {E S:Type}{mult:E→ℕ}
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)

/-- Extra source types are the actual selected physical mark,
chosen Wick slot labels and numbered graph/contour/ratio/guard
records. They are not raw physical site labels. Their concrete
complete support record comes from the original corresponding
source producer. -/
inductive ActualOldFullSelectedOccurrence432
    (Raw Assigned Graph Contour Ratio Guard:Type)
  | oldE (e:{i:Σe:E,Fin (mult e) // i∈R.oldE})
  | optional (s:{i:S // i∈R.optionalS})
  | startup (A:{i:D.Owner432 // i∈R.owners})
  | region (i:Fin R.regions.length)
  | raw (i:Raw)
  | assigned (i:Assigned)
  | graph (i:Graph)
  | contour (i:Contour)
  | ratio (i:Ratio)
  | guard (i:Guard)

variable {Raw Assigned Graph Contour Ratio Guard:Type}
local notation "Key" => ActualOldFullSelectedOccurrence432 D R Raw Assigned Graph Contour Ratio Guard

/-- Original exact selected occurrence data from each actual
source; guardRaw/guardCoarse and structural support are complete
original numerical and selector halos for this very key. The four
original inherited roles below use their literal stored read list,
never a read list fabricated from their evaluated coefficient. -/
structure ActualOldFullSelectedOccurrenceData432 where
  data:Key→ActualOldPhysicalSupportRecord432 (n:=N.val)(m:=M.val)
  oldE:∀e,(data (.oldE e)).reads=R.oldERead e.val
  optional:∀s,(data (.optional s)).reads=R.optionalRead s.val
  startup:∀A,(data (.startup A)).reads=R.ownerRead A.val
  region:∀i,(data (.region i)).reads=(R.regions.get i).reads

variable (T:ActualOldFullSelectedOccurrenceData432 (Raw:=Raw)(Assigned:=Assigned)
  (Graph:=Graph)(Contour:=Contour)(Ratio:=Ratio)(Guard:=Guard) D R)
variable {FineCell CoarseCell:Type}(L:ℕ)(F:ActualAuxiliaryForestPaths N.val)
variable (CF:CellComplex (n:=N.val)(Cell:=FineCell))(CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
local notation "Comp" => (ActualOldPhysicalOccurrenceGraph432 L F CF CC T.data).ConnectedComponent

def actualOldSelectedOccurrenceOwner432(i:Key):Comp:=
  actualOldPhysicalOccurrenceComponent432 L F CF CC T.data i

def actualOldSelectedEIn432(c:Comp)(e:Σe:E,Fin (mult e)):Prop:=
  ∃he:e∈R.oldE,actualOldSelectedOccurrenceOwner432 D R T L F CF CC (.oldE ⟨e,he⟩)=c

def actualOldSelectedOptionalIn432(c:Comp)(s:S):Prop:=
  ∃hs:s∈R.optionalS,actualOldSelectedOccurrenceOwner432 D R T L F CF CC (.optional ⟨s,hs⟩)=c

def actualOldSelectedKIn432(c:Comp)(A:D.Owner432):Prop:=
  ∃hA:A∈R.owners,actualOldSelectedOccurrenceOwner432 D R T L F CF CC (.startup ⟨A,hA⟩)=c

def actualOldSelectedRegionIn432(c:Comp)(i:Fin R.regions.length):Prop:=
  actualOldSelectedOccurrenceOwner432 D R T L F CF CC (.region i)=c

/-- Actual complete component's inherited and comparison
rosters, using the original list order. Guard reads are selected
from their own actual finite numbered guard family: do not
reuse the entire global guard list in every component. -/
def actualOldSelectedComponentRestriction432
    [Fintype Guard](c:Comp):
    ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult where
  oldE:=R.oldE.filter (fun e=>decide (actualOldSelectedEIn432 D R T L F CF CC c e))
  oldENodup:=R.oldENodup.filter _
  optionalS:=R.optionalS.filter (fun e=>decide (actualOldSelectedOptionalIn432 D R T L F CF CC c e))
  optionalNodup:=R.optionalNodup.filter _
  owners:=R.owners.filter (fun e=>decide (actualOldSelectedKIn432 D R T L F CF CC c e))
  ownerNodup:=R.ownerNodup.filter _
  regions:=((List.finRange R.regions.length).filter (fun i=>
    decide (actualOldSelectedRegionIn432 D R T L F CF CC c i))).map R.regions.get
  oldERead:=R.oldERead
  optionalRead:=R.optionalRead
  ownerRead:=R.ownerRead
  guardReads:=((Finset.univ.filter fun i:Guard=>
      actualOldSelectedOccurrenceOwner432 D R T L F CF CC (.guard i)=c).toList).flatMap
        (fun i=>(T.data (.guard i)).reads)

theorem actualOldSelectedComponentKMembership432 [Fintype Guard](c:Comp)
    (A:{i:D.Owner432 // i∈R.owners}):
    A.val∈(actualOldSelectedComponentRestriction432 D R T L F CF CC c).owners↔
      actualOldSelectedOccurrenceOwner432 D R T L F CF CC (.startup A)=c:=by
  simp [actualOldSelectedComponentRestriction432,actualOldSelectedKIn432,A.property]

/-- Actual exceptional force mark attaches to its existing K
owner in the same selected complete graph. The genuine mark
and K read hulls meet at the physical projected source y; this
witness must be provided by the explicit actual p/owner routing,
not by a numerical nonzero test. -/
theorem actualOldSelectedExceptionalOwner432 [Fintype Guard](i:Raw)
    (A:{i:D.Owner432 // i∈R.owners})(y:NativeSite M.val)
    (hi:y∈(T.data (.raw i)).support L F CF CC)
    (hA:y∈(T.data (.startup A)).support L F CF CC):
    A.val∈(actualOldSelectedComponentRestriction432 D R T L F CF CC
      (actualOldSelectedOccurrenceOwner432 D R T L F CF CC (.raw i))).owners:=by
  apply (actualOldSelectedComponentKMembership432 D R T L F CF CC _ A).mpr
  exact actualOldPhysicalOccurrenceOverlap432 L F CF CC T.data (.startup A) (.raw i) y hA hi

end
end Step17Source.Occupied.Marked
