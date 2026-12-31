import Step05ActualFirstCompleteRepairReadSplit432
import Step05ActualOriginalRadiusInstructionLocality432

/-! Original complete instruction windows attached to the ACTUAL
first-step coarse and both raw hard-fine repair reads. Same ξ roster
and same original padding; no fresh arbitrary instructionSites.
Numerical geometry equality still requires native periodic local
patch equivalence and ordered net registration. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualRepairInstructionOrbit851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualReplicaPlaquette851
variable {N M:ℕ+}{FineCell CoarseCell:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

/-- Original K(1000H+H) center/radius dependency plus the actual
five descending passes and bounded owner/frame orientation reads.
100H exceeds the fixed B40H torus geometry extraction window.
The separate former c+2 independence padding remains explicit. -/
def actualOriginalRepairCompleteCenterRadius432 (H:ℕ):ℕ:=
  actualRadiusCompleteRecordWindow432 H+100*H

def actualCoarseOriginalInstructionSites432 (H:ℕ)(cutC:Paper.Lattice M)
    (e:Paper.Lattice M×Fin 4):Finset (NativeSite M.val):=
  actualSiteBall (actualOriginalRepairCompleteCenterRadius432 H)
    (toNativeSite ((siteEquiv M cutC).symm e.1))

/-- Actual Vstar reads two true hard-fine owned reference links.
The first and second hard half each receive their original ξ window;
their union, not the nearer endpoint only, is retained. -/
def actualVstarOriginalInstructionSites432 (H:ℕ)(cutHard:Paper.Lattice (N*2))
    (e:CoarseLink N):Finset (NativeSite (N*2).val):=
  actualSiteBall (actualOriginalRepairCompleteCenterRadius432 H)
    (toNativeSite ((siteEquiv (N*2) cutHard).symm (firstLink N e).1))∪
  actualSiteBall (actualOriginalRepairCompleteCenterRadius432 H)
    (toNativeSite ((siteEquiv (N*2) cutHard).symm (secondLink N e).1))

def actualCoarseLiteralRepairOccurrence432
    (H:ℕ)(C:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (cutC:Paper.Lattice M)(e:Paper.Lattice M×Fin 4):ActualOutputDecoratedRead N M:=
  actualCoarseReferenceReadSubset432 C cutC (actualCoarseOriginalInstructionSites432 H cutC)
    (1000*H) e

def actualVstarLiteralRepairOccurrence432
    (H:ℕ)(C:CellComplex (n:=(N*2).val)(Cell:=FineCell))
    (cutHard:Paper.Lattice (N*2))(e:CoarseLink N):ActualOutputDecoratedRead N M:=
  actualFirstVstarReadSubset432 C cutHard (actualVstarOriginalInstructionSites432 H cutHard)
    (1000*H) e

/-- Exact guard membership at every original coarse potential read
center, including all rejected center/radius and cell parent tests.
ξ finite raw C(v,z),A(w) roster remains keyed by that center. -/
theorem actualCoarseLiteralInstructionReadIncluded432
    (H:ℕ)(C:CellComplex (n:=M.val)(Cell:=CoarseCell))(cutC:Paper.Lattice M)
    (e:Paper.Lattice M×Fin 4)(x:NativeSite M.val)
    (hx:nativeSupDist (toNativeSite ((siteEquiv M cutC).symm e.1)) x≤
      actualOriginalRepairCompleteCenterRadius432 H):
    x∈(actualCoarseLiteralRepairOccurrence432 (N:=N) H C cutC e).output:=by
  have hS:x∈actualCoarseOriginalInstructionSites432 H cutC e:=
    distInBall _ _ _ hx
  exact Finset.mem_union_right _ (actualInstructionCenterPadding_self432 _ _ _ hS)

theorem actualVstarLiteralInstructionReadIncluded432
    (H:ℕ)(C:CellComplex (n:=(N*2).val)(Cell:=FineCell))
    (cutHard:Paper.Lattice (N*2))(e:CoarseLink N)(x:NativeSite (N*2).val)
    (hx:nativeSupDist (toNativeSite ((siteEquiv (N*2) cutHard).symm (firstLink N e).1)) x≤
        actualOriginalRepairCompleteCenterRadius432 H ∨
      nativeSupDist (toNativeSite ((siteEquiv (N*2) cutHard).symm (secondLink N e).1)) x≤
        actualOriginalRepairCompleteCenterRadius432 H):
    siteEquiv (N*2) cutHard (fromNativeSite x)∈
      (actualVstarLiteralRepairOccurrence432 (M:=M) H C cutHard e).fine.tagLawReads:=by
  classical
  have hS:x∈actualVstarOriginalInstructionSites432 H cutHard e:=by
    rcases hx with hh|hh
    · exact Finset.mem_union_left _ (distInBall _ _ _ hh)
    · exact Finset.mem_union_right _ (distInBall _ _ _ hh)
  exact Finset.mem_image.mpr ⟨x,actualInstructionCenterPadding_self432 _ _ _ hS,rfl⟩

/-- The two original physical projections are explicit and labelled.
A crossing X follows actualFirstXCoarseDependency; no coarse
reference is read on a noncrossing raw tree leaf. Other sector,
priority, seed/frozen and ordered path occurrences are kept in
their existing guards, not replaced by a repair-only roster. -/
def actualFirstLiteralCoarseReadMap432
    (H:ℕ)(C:CellComplex (n:=M.val)(Cell:=CoarseCell))(cutC:Paper.Lattice M)
    (guards:(Paper.Lattice M×Fin 4)→List (ActualOutputDecoratedRead N M))
    (e:Paper.Lattice M×Fin 4):List (ActualOutputDecoratedRead N M):=
  actualCoarseLiteralRepairOccurrence432 H C cutC e::guards e

def actualFirstLiteralVstarReadMap432
    (H:ℕ)(C:CellComplex (n:=(N*2).val)(Cell:=FineCell))
    (cutHard:Paper.Lattice (N*2))
    (guards:CoarseLink N→List (ActualOutputDecoratedRead N M))(e:CoarseLink N):
    List (ActualOutputDecoratedRead N M):=
  actualVstarLiteralRepairOccurrence432 H C cutHard e::guards e

def actualFirstLiteralXReadMap432
    (H L:ℕ)(C:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (rawSubset:(Paper.Lattice N×Fin 4)→ActualOutputDecoratedRead N M)
    (coarseGuards:(Paper.Lattice M×Fin 4)→List (ActualOutputDecoratedRead N M))
    (guards:(Paper.Lattice N×Fin 4)→List (ActualOutputDecoratedRead N M))
    (e:Paper.Lattice N×Fin 4):List (ActualOutputDecoratedRead N M):=
  actualFirstXReadMap432 L cutF cutC rawSubset
    (actualFirstLiteralCoarseReadMap432 H C cutC coarseGuards) guards e

#print axioms actualCoarseLiteralInstructionReadIncluded432
#print axioms actualVstarLiteralInstructionReadIncluded432
end Step17Source.Occupied.Marked
