import ActualOccupiedInstructionMaskAllocation432

/-! Final actual finite instruction allocation: true displacement
cycles from original instruction field, observed mask from actual
complete repair-record component geometry, and actual auxiliary mark
owner. Compose with strict actual piece-marginal constructors and
whole field grouping. No arbitrary allocation argument. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairInstructionOrbit851 XuGap.ActualRepairColorWord851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable {n:ℕ}[NeZero n]
local instance : NeZero (384*n):=⟨by have h:=NeZero.ne n;omega⟩
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
variable {V C:Type}[Fintype V][Fintype C][DecidableEq C]
variable (D:V→ActualOutputDecoratedRead N M)(π:NativeSite n→NativeSite M.val)
variable (owner:V→C)(centers:V→Finset Index)
variable (r:ℕ)(hp:∀v u,owner v=owner u↔(actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
variable (hHalo:∀v,(actualInstructionReadHalo (actualRecordCentresNative (n:=n) centers) (3*384*r) v).image π
  ⊆projectedDecoratedSupport N M L cutN (D v))
variable (hn:2*(384*r)<n)

def actualCycleQ (v:ActualInstructionCycleKey (n:=n) (384*r)):ℕ:=
  cyclePeriod (n:=n) v.1.val.val-1

include hn in
theorem actualCycleQ_succ (v:ActualInstructionCycleKey (n:=n) (384*r)):
    actualCycleQ r v+1=cyclePeriod (n:=n) v.1.val.val:=by
  have hzero:nativeDisplacement (n:=n) v.1.val.val≠0:=
    nativeDisplacementNeZero (n:=n) v.1.val.val (384*r) v.1.property v.1.val.property hn
  have hper:=cyclePeriodTwo v.1.val.val hzero
  unfold actualCycleQ
  omega

/-- Actual observed cyclic mask at true q+1 index (just a length
transport, preserving every native cycle position). -/
def actualPhysicalCycleObserved (v:ActualInstructionCycleKey (n:=n) (384*r))
    (i:Fin(actualCycleQ r v+1)):Option C:=
  actualPhysicalCycleMask owner centers r v.1 v.2 (Fin.cast (actualCycleQ_succ r hn v) i)

theorem actualPhysicalCycleObservedAdjacent (v:ActualInstructionCycleKey (n:=n) (384*r)):
    ActualMaskAdjacent (actualPhysicalCycleObserved owner centers r hn v):=by
  intro i c d hc hd
  have he:Fin.cast (actualCycleQ_succ r hn v) (i+1)=
      cycleNext v.1.val.val (Fin.cast (actualCycleQ_succ r hn v) i):=by
    apply Fin.ext
    simp [Fin.val_add,cycleNext,actualCycleQ_succ r hn v]
  exact actualPhysicalCycleMaskAdjacent N M L cutN D π owner centers r hp hHalo
    v.1 v.2 _ c d hc (by simpa [actualPhysicalCycleObserved,he] using hd)

/-- NO arbitrary cycle allocation input. Each true original cycle
chooses none/single/actual observed gap tree from exact mask. -/
def actualPhysicalCycleAllocation (v:ActualInstructionCycleKey (n:=n) (384*r)):
    ActualCycleAllocation (actualCycleQ r v) C:=
  actualCycleAllocationFromObserved (actualPhysicalCycleObserved owner centers r hn v)
    (actualPhysicalCycleObservedAdjacent N M L cutN D π owner centers r hp hHalo hn v)

variable {G:Type}[Fintype G][Nonempty G][DecidableEq G]

/-- Actual physical full instruction marginal receipts built from
complete graph record geometry: actual cycle allocation as above
and actual auxiliary scaled mark owner mask. This is the same
original normalized instruction field, not site-independent colors.
Actual record functions use only recovered owner read coordinates
(whole cycle if single owner, exact leaf positions if split). -/
def actualPhysicalInstructionReceipts:
    ActualInstructionFieldReceipts (C:=C)(n:=n) (384*r) (G:=G):=
  actualAllocatedInstructionFieldReceipts (384*r) hn
    (actualPhysicalCycleAllocation N M L cutN D π owner centers r hp hHalo hn)
    (actualAuxComponentMask owner centers r)

/-- Exact finite grouped actual instruction test. Each component's
test is its full physical simultaneous occupied matching/repair
read, not independently Wick-evaluated input vertex. -/
theorem actualPhysicalInstructionGroupedExpectation
    (f:∀c:C,(∀p:ActualInstructionPiece (n:=n) (384*r),
      (actualPhysicalInstructionReceipts N M L cutN D π owner centers r hp hHalo hn (G:=G) p).Local c)→ℂ):
    let receipts:=actualPhysicalInstructionReceipts N M L cutN D π owner centers r hp hHalo hn (G:=G)
    (∑a:DisplacementFields (n:=n) (384*r)×ScaledMarks n G,(instructionLaw (384*r) a:ℂ)*
      ∏c:C,f c (fun p=>(receipts p).read (actualInstructionPieceEquiv (384*r) a p) c))=
      ∏c:C,∑y:(∀p:ActualInstructionPiece (n:=n) (384*r),(receipts p).Local c),
        (∏p,(receipts p).law c (y p))*f c y:=by
  intro receipts
  exact actualInstructionFieldFromReceipts (384*r) receipts f

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualPhysicalCycleObservedAdjacent
#print axioms Step17Source.Occupied.HardTwo.actualPhysicalInstructionGroupedExpectation
