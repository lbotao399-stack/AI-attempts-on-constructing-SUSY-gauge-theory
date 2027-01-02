import ActualOriginalMaskFrozenCommonFineJan02
import ActualOldPhysicalReadToken432
import ActualLemma11FiniteSelectedComponentPartition432
import ActualOldSelectedComponentInheritedRoleOrder432
import ActualOldSelectedComponentPostReadRegistry432

/-!
Same original numbered selected factors, corrected complete reads.
New compatible-field link queries expand into the original raw and
selected repaired value routes of the actual SAME auxiliary forest.
Raw coarse Scl reads are held separately from queries of repaired W.
The added original one-site reads are projected directly to their
native centered output parent, never through the doubled hard-two
target. Recompute graph components on the enlarged support without
redeciding original masks or inventing an independent factor label.
Source candidate, strict native replay pending.
-/
noncomputable section
namespace Step17Source.Occupied.Marked.OriginalCorrectedReadRosterJan02
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualRepairReferenceCell851
open XuGap.ActualCommonTreeGauge851 XuGap.ActualOriginalMaskFrozenCommonFineJan02
open scoped BigOperators

variable {n m:ℕ}[NeZero n][NeZero m]

/-- Added role tokens. The existing old role token retains its exact
original semantics, including ordinary clipped raw column. -/
inductive CorrectedRead (n m:ℕ)
  | old (r:ActualOldPhysicalRead432 n m)
  | compatible (e:Link n)
  | rawCoarse (e:Link m)

def sameCommonForest (F:ActualAuxiliaryForestPaths n):CommonForest n where
  root := F.root
  route := F.route
  endpoint := F.endpoint
  rootPath := F.rootPath

/-- The original mask-fixed corrected compatible link uses both raw
endpoint tree paths, repaired values only on the true assigned link
subset, and the literal actual coarse replica crossing query. -/
def expandCompatible (L:ℕ)(assigned:Finset (Link n))
    (F:ActualAuxiliaryForestPaths n)(e:Link n):List (ActualOldPhysicalRead432 n m) :=
  ((completeFineRead (sameCommonForest F) e).toList.map ActualOldPhysicalRead432.raw) ++
  (((completeFineRead (sameCommonForest F) e).filter fun l=>l∈assigned).toList.map
    ActualOldPhysicalRead432.incoming) ++
  ((replicaRead (m:=m) L e).toList.map ActualOldPhysicalRead432.coarse)

def expandOld (L:ℕ)(assigned:Finset (Link n))(F:ActualAuxiliaryForestPaths n):
    CorrectedRead n m→List (ActualOldPhysicalRead432 n m)
  | .old r => [r]
  | .compatible e => expandCompatible L assigned F e
  | .rawCoarse _ => []

def rawCoarseQuery : CorrectedRead n m→Option (Link m)
  | .rawCoarse e => some e
  | _ => none

def expandedOldReadList (L:ℕ)(assigned:Finset (Link n))(F:ActualAuxiliaryForestPaths n)
    (r:List (CorrectedRead n m)):List (ActualOldPhysicalRead432 n m) :=
  r.flatMap (expandOld L assigned F)

def correctedRawCoarseSet (r:List (CorrectedRead n m)):Finset (Link m) :=
  (r.filterMap rawCoarseQuery).toFinset

/-- Apply the existing original complete raw repair/column closure to
the enlarged literal list. All actual guard, ratio and negative
membership raw queries are still in the original guardRaw packet. -/
def correctedFullRaw {FineCell:Type}(L:ℕ)(assigned:Finset (Link n))
    (F:ActualAuxiliaryForestPaths n)(CF:CellComplex (n:=n)(Cell:=FineCell))
    (r:List (CorrectedRead n m))(guardRaw:Finset (Link n)):Finset (Link n) :=
  (ActualOldPhysicalRead432.fullRawSet (expandedOldReadList L assigned F r) F CF guardRaw)

def correctedFullCoarse {CoarseCell:Type}(L:ℕ)(assigned:Finset (Link n))
    (F:ActualAuxiliaryForestPaths n)(CC:CellComplex (n:=m)(Cell:=CoarseCell))
    (r:List (CorrectedRead n m))(guardCoarse:Finset (Link m)):Finset (Link m) :=
  ActualOldPhysicalRead432.fullCoarseSet (expandedOldReadList L assigned F r)
    L CC (guardCoarse∪correctedRawCoarseSet r)

/-- Correct original one-site parent image for added raw fine queries.
The endpoint of a stored link is included, not just its initial site. -/
def projectFineLinks (L:ℕ)(s:Finset (Link n)):Finset (NativeSite m) :=
  s.biUnion (fun e=>{nativeCenteredParent (m:=m) L e.1,
    nativeCenteredParent (m:=m) L (advance e.1 e.2)})
def projectCoarseLinks (s:Finset (Link m)):Finset (NativeSite m) :=
  s.biUnion (fun e=>{toNativeSite e.1,toNativeSite (advance e.1 e.2)})

/-- Direct complete added output support. explicitFine records the
actual physical coordinates of explicit Z operands, not invented
new Gaussian coordinates. Old fine/coarse endpoint site tokens
are also retained. -/
def correctedAddedSupport {FineCell CoarseCell:Type}(L:ℕ)(assigned:Finset (Link n))
    (F:ActualAuxiliaryForestPaths n)(CF:CellComplex (n:=n)(Cell:=FineCell))
    (CC:CellComplex (n:=m)(Cell:=CoarseCell))(r:List (CorrectedRead n m))
    (guardRaw explicitFine:Finset (Link n))(guardCoarse:Finset (Link m)):
    Finset (NativeSite m) :=
  let old:=expandedOldReadList L assigned F r
  projectFineLinks L (correctedFullRaw L assigned F CF r (guardRaw∪explicitFine)) ∪
  projectCoarseLinks (correctedFullCoarse L assigned F CC r guardCoarse) ∪
  (ActualOldPhysicalRead432.fineSiteSet old).image (nativeCenteredParent (m:=m) L) ∪
  (ActualOldPhysicalRead432.coarseSiteSet old).image toNativeSite


/-- Keep all existing actual decorated source support and enlarge its
output-site component by the actual directly projected new physical
queries. The existing fine decorated record itself is untouched. -/
def correctedDecoratedRead {N M:ℕ+}(D:ActualOutputDecoratedRead N M)
    (more:Finset (NativeSite M.val)):ActualOutputDecoratedRead N M :=
  {D with output:=D.output∪more}

/-- Actual direct supported extension of the existing decorated key,
using the literal role token list and same original forest/selection. -/
def correctedPhysicalDecoratedRead {N M:ℕ+}{FineCell CoarseCell:Type}
    [NeZero N.val][NeZero M.val](L:ℕ)(assigned:Finset (Link N.val))
    (F:ActualAuxiliaryForestPaths N.val)(CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))(r:List (CorrectedRead N.val M.val))
    (guardRaw explicitFine:Finset (Link N.val))(guardCoarse:Finset (Link M.val))
    (D:ActualOutputDecoratedRead N M):ActualOutputDecoratedRead N M :=
  correctedDecoratedRead D (correctedAddedSupport L assigned F CF CC r guardRaw explicitFine guardCoarse)

theorem projected_corrected_eq (N M:ℕ+)(L:ℕ)(cut:Paper.Lattice N)
    (D:ActualOutputDecoratedRead N M)(more:Finset (NativeSite M.val)):
    projectedDecoratedSupport N M L cut (correctedDecoratedRead D more)=
      projectedDecoratedSupport N M L cut D∪more := by
  simp [projectedDecoratedSupport,correctedDecoratedRead,Finset.union_assoc]

/-- Old components refine (may merge into) the corrected actual
component graph. No selected numbered physical factor is repeated
or replaced by a second coefficient just because its reads grow. -/
theorem oldGraph_refines_corrected {Key:Type*}(N M:ℕ+)(L:ℕ)(cut:Paper.Lattice N)
    (D:Key→ActualOutputDecoratedRead N M)(more:Key→Finset (NativeSite M.val)):
    actualProjectedDecoratedComponents N M L cut D ≤
      actualProjectedDecoratedComponents N M L cut (fun k=>correctedDecoratedRead (D k) (more k)) := by
  intro i j hij
  rcases hij with ⟨hne,hn⟩
  refine ⟨hne,?_⟩
  intro h
  apply hn
  rw [Finset.disjoint_left]
  intro x hx hy
  exact Finset.disjoint_left.mp h
    (by rw [projected_corrected_eq];exact Finset.mem_union_left _ hx)
    (by rw [projected_corrected_eq];exact Finset.mem_union_left _ hy)

section ActualSelected
variable {Seed K Optional:Type*}
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (N M:ℕ+)(L:ℕ)(cut:Paper.Lattice N)
variable (S:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))
local notation "Key" => ActualSelectedGasKey S
variable (D:Key→ActualOutputDecoratedRead N M)
variable (more:Key→Finset (NativeSite M.val))
local notation "Dnew" => fun k=>correctedDecoratedRead (D k) (more k)

theorem actualComponent_refinement (i:Key):
    actualSelectedGasComponent N M L cut S D i ⊆
      actualSelectedGasComponent N M L cut S Dnew i := by
  intro j hj
  rw [actualSelectedGasComponent_mem] at hj ⊢
  exact SimpleGraph.Reachable.mono (oldGraph_refines_corrected N M L cut D more) hj

/-- New exact component order is obtained by restricting the SAME
original complete physical factor order; it is not an arbitrary
permutation of corrected components and retains every numbered copy. -/
def correctedOrderedKeys (global:List Key)(i:Key):List Key :=
  global.filter fun j=>decide (j∈actualSelectedGasComponent N M L cut S Dnew i)

theorem correctedOrderedKeys_nodup (global:List Key)(hg:global.Nodup)(i:Key):
    (correctedOrderedKeys N M L cut S D more global i).Nodup := by
  exact hg.filter _

theorem correctedOrderedKeys_exact (global:List Key)(hg:∀ j:Key,j∈global)(i j:Key):
    j∈correctedOrderedKeys N M L cut S D more global i ↔
      j∈actualSelectedGasComponent N M L cut S Dnew i := by
  simp [correctedOrderedKeys,hg]

end ActualSelected
section OccupiedOrder
open OriginalActualCompletePathMatrix948
variable {G E Seed K Optional:Type*}[Fintype G][DecidableEq G]
  [Fintype E][DecidableEq E][DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (D SLog:PathMatrix G G)
local instance : Fintype (ActualPostGraphKey D):=by
  letI : ∀i j:G,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI : ∀i:G,Fintype (SLog.Path i i):=fun i=>SLog.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (mult:ActualStageExponentKey D SLog E→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (N M:ℕ+)(L:ℕ)(cut:Paper.Lattice N)
variable (read:Key→ActualOutputDecoratedRead N M)(more:Key→Finset (NativeSite M.val))
local notation "Rnew" => fun k=>correctedDecoratedRead (read k) (more k)
local notation "cnew" i => actualPhysicalComponentOf N M L cut Bank Rnew i

/-- Exact input of the existing actual inherited E/K/optional role
projection: the filtered original physical order of the recomputed
corrected connected component, not a freely supplied new order. -/
def correctedActualOrderedComponent (global:List Key)
    (hn:global.Nodup)(hg:∀j:Key,j∈global)(i:Key):
    ActualOldOrderedComponentKeys432 D SLog mult Bset Kset O N M L cut Rnew (cnew i) where
  keys:=correctedOrderedKeys N M L cut Bank read more global i
  nodup:=correctedOrderedKeys_nodup N M L cut Bank read more global hn i
  exact:=fun j=>correctedOrderedKeys_exact N M L cut Bank read more global hg i j

/-- Original numerical prior-role decoder on the corrected actual
component. Current graph/closed scalar and mandatory seed are still
excluded by the SAME original decoder and enter their own post/seed
role source, not the old exterior product twice. -/
def correctedActualInheritedRoles (global:List Key)
    (hn:global.Nodup)(hg:∀j:Key,j∈global)(i:Key):
    List (ActualOldComponentInheritedRole432 D SLog mult) :=
  actualOldComponentInheritedRoles432 D SLog mult Bset Kset O N M L cut Rnew (cnew i)
    (correctedActualOrderedComponent D SLog mult Bset Kset O N M L cut read more global hn hg i)

theorem correctedActualInheritedRoles_nodup (global:List Key)
    (hn:global.Nodup)(hg:∀j:Key,j∈global)(i:Key):
    (correctedActualInheritedRoles D SLog mult Bset Kset O N M L cut read more global hn hg i).Nodup :=
  actualOldComponentInheritedRoles_nodup432 D SLog mult Bset Kset O N M L cut Rnew (cnew i)
    (correctedActualOrderedComponent D SLog mult Bset Kset O N M L cut read more global hn hg i)

end OccupiedOrder

end Step17Source.Occupied.Marked.OriginalCorrectedReadRosterJan02
end
#print axioms Step17Source.Occupied.Marked.OriginalCorrectedReadRosterJan02.projected_corrected_eq
#print axioms Step17Source.Occupied.Marked.OriginalCorrectedReadRosterJan02.oldGraph_refines_corrected
#print axioms Step17Source.Occupied.Marked.OriginalCorrectedReadRosterJan02.actualComponent_refinement
#print axioms Step17Source.Occupied.Marked.OriginalCorrectedReadRosterJan02.correctedOrderedKeys_exact

#print axioms Step17Source.Occupied.Marked.OriginalCorrectedReadRosterJan02.correctedActualOrderedComponent
#print axioms Step17Source.Occupied.Marked.OriginalCorrectedReadRosterJan02.correctedActualInheritedRoles_nodup
