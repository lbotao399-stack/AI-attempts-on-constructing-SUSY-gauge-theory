import ActualOccupiedInstructionPhysicalAllocation432

/-! Literal original reference instruction field over deterministic separated
filled cells. This is the unweighted reference law in Limits (7), not the
physical interacting density or a conditional law given its selected branch.
Cell centers are the complete determination-read centers of the actual
observations, on their own lattice. -/

noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairInstructionOrbit851 XuGap.ActualRepairColorWord851
open scoped BigOperators
variable {n:ℕ}[NeZero n]
local instance : NeZero (384*n):=⟨by have h:=NeZero.ne n;omega⟩
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
variable {C:Type*}[Fintype C][DecidableEq C]
variable (centers:C→Finset Index)(r:ℕ)
variable (hsep:∀c d:C,c≠d→∀x∈centers c,∀y∈centers d,
  3*384*r<nativeSupDist (nativeDisplacement (n:=n) x) (nativeDisplacement (n:=n) y))

def actualFilledCellColorReads (c:C):Finset (NativeSite n):=by
  classical
  exact (centers c).biUnion (actualInstructionColorRecordSites (n:=n) r)

def actualFilledCellAuxReads (c:C):Finset (Site (384*n)):=by
  classical
  exact (centers c).biUnion (actualInstructionAuxRecordSites (n:=n) r)

include hsep in
theorem actualFilledCellColorsSeparate (c d:C)(hne:c≠d)(x y:NativeSite n)
    (hx:x∈actualFilledCellColorReads (n:=n) centers r c)
    (hy:y∈actualFilledCellColorReads (n:=n) centers r d):
    384*r<nativeSupDist x y:=by
  classical
  obtain ⟨a,ha,hx⟩:=Finset.mem_biUnion.mp hx
  obtain ⟨b,hb,hy⟩:=Finset.mem_biUnion.mp hy
  exact actualColorRecordSeparated r a b x y (hsep c d hne a ha b hb) hx hy

include hsep in
theorem actualFilledCellAuxSeparate (c d:C)(hne:c≠d):
    Disjoint (actualFilledCellAuxReads (n:=n) centers r c)
      (actualFilledCellAuxReads (n:=n) centers r d):=by
  classical
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨a,ha,hz⟩:=Finset.mem_biUnion.mp hz
  obtain ⟨b,hb,hz'⟩:=Finset.mem_biUnion.mp hz'
  exact (Finset.disjoint_left.mp (actualAuxRecordSeparated r a b
    (hsep c d hne a ha b hb))) hz hz'

def actualFilledCellColorMask (x:NativeSite n):Option C:=by
  classical
  exact if h:∃c,x∈actualFilledCellColorReads (n:=n) centers r c
    then some (Classical.choose h) else none

def actualFilledCellAuxMask (x:Site (384*n)):Option C:=by
  classical
  exact if h:∃c,x∈actualFilledCellAuxReads (n:=n) centers r c
    then some (Classical.choose h) else none

theorem actualFilledCellColorMaskRead (x:NativeSite n)(c:C)
    (hx:actualFilledCellColorMask centers r x=some c):
    x∈actualFilledCellColorReads (n:=n) centers r c:=by
  classical
  unfold actualFilledCellColorMask at hx
  split at hx
  · rename_i h
    exact (Option.some.inj hx) ▸ Classical.choose_spec h
  · contradiction

include hsep in
theorem actualFilledCellColorMaskOwn (x:NativeSite n)(c:C)
    (hx:x∈actualFilledCellColorReads (n:=n) centers r c):
    actualFilledCellColorMask centers r x=some c:=by
  classical
  unfold actualFilledCellColorMask
  rw [dif_pos ⟨c,hx⟩]
  congr 1
  by_contra hn
  have hread:=Classical.choose_spec (show ∃d,x∈actualFilledCellColorReads (n:=n) centers r d from ⟨c,hx⟩)
  have hs:=actualFilledCellColorsSeparate centers r hsep _ c hn x x hread hx
  rw [XuGap.ActualGeneratedSeedGeometry851.nativeSupSelf] at hs
  omega

include hsep in
theorem actualFilledCellAuxMaskOwn (x:Site (384*n))(c:C)
    (hx:x∈actualFilledCellAuxReads (n:=n) centers r c):
    actualFilledCellAuxMask centers r x=some c:=by
  classical
  unfold actualFilledCellAuxMask
  rw [dif_pos ⟨c,hx⟩]
  congr 1
  by_contra hn
  have hread:=Classical.choose_spec (show ∃d,x∈actualFilledCellAuxReads (n:=n) centers r d from ⟨c,hx⟩)
  exact (Finset.disjoint_left.mp (actualFilledCellAuxSeparate centers r hsep _ c hn)) hread hx

variable (hn:2*(384*r)<n)
def actualFilledCellCycleMask (v:ActualInstructionCycleKey (n:=n) (384*r))
    (i:Fin(actualCycleQ r v+1)):Option C:=
  actualFilledCellColorMask centers r (cycleEquiv v.1.val.val
    (v.2,Fin.cast (actualCycleQ_succ r hn v) i))

include hsep in
theorem actualFilledCellCycleAdjacent (v:ActualInstructionCycleKey (n:=n) (384*r)):
    ActualMaskAdjacent (actualFilledCellCycleMask centers r hn v):=by
  intro i c d hc hd
  let j:=Fin.cast (actualCycleQ_succ r hn v) i
  let x:=cycleEquiv v.1.val.val (v.2,j)
  let y:=cycleEquiv v.1.val.val (v.2,cycleNext v.1.val.val j)
  have he:Fin.cast (actualCycleQ_succ r hn v) (i+1)=
      cycleNext v.1.val.val j:=by
    apply Fin.ext
    simp [j,Fin.val_add,cycleNext,actualCycleQ_succ r hn v]
  have hcx:actualFilledCellColorMask centers r x=some c:=hc
  have hdy:actualFilledCellColorMask centers r y=some d:=by
    simpa [actualFilledCellCycleMask,he,y] using hd
  by_contra hne
  have hs:=actualFilledCellColorsSeparate centers r hsep c d hne x y
    (actualFilledCellColorMaskRead centers r x c hcx)
    (actualFilledCellColorMaskRead centers r y d hdy)
  have hdist:nativeSupDist x y≤384*r:=by
    apply Nat.find_min' (existsRadius x y)
    exact ⟨v.1.val.val,(actualCycleNext v.1.val.val v.2 j).symm,v.1.val.property⟩
  omega

variable {G:Type*}[Fintype G][Nonempty G][DecidableEq G]
/-- Same full original cycle/mark measure, deterministic cell owner map
rather than interacting component graph. -/
def actualFilledCellInstructionReceipts:
    ActualInstructionFieldReceipts (C:=C)(n:=n) (384*r) (G:=G):=
  actualAllocatedInstructionFieldReceipts (384*r) hn
    (fun v=>actualCycleAllocationFromObserved (actualFilledCellCycleMask centers r hn v)
      (actualFilledCellCycleAdjacent centers r hsep hn v))
    (actualFilledCellAuxMask centers r)

/-- Product expectation for complete local input instruction test tuples;
every literal observed coordinate lies in its own receipt; single-owner
cycles retain their whole actual law. -/
theorem actualFilledCellInstructionProduct
    (f:∀c:C,(∀p:ActualInstructionPiece (n:=n) (384*r),
      (actualFilledCellInstructionReceipts centers r hsep hn (G:=G) p).Local c)→ℂ):
    let receipts:=actualFilledCellInstructionReceipts centers r hsep hn (G:=G)
    (∑a:DisplacementFields (n:=n) (384*r)×ScaledMarks n G,(instructionLaw (384*r) a:ℂ)*
      ∏c:C,f c (fun p=>(receipts p).read (actualInstructionPieceEquiv (384*r) a p) c))=
      ∏c:C,∑y:(∀p:ActualInstructionPiece (n:=n) (384*r),(receipts p).Local c),
        (∏p,(receipts p).law c (y p))*f c y:=by
  intro receipts
  exact actualInstructionFieldFromReceipts (384*r) receipts f

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFilledCellInstructionProduct
