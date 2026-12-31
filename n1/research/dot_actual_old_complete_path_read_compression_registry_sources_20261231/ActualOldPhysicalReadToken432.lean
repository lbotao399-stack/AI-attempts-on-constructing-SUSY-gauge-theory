import ActualOldFirstHeldPrimitiveSource432
import ActualOldCompleteUsedReadMarginal432

/-! Actual original old first occupied path callback labels.
Each numerical read retains its physical role (raw, clipped
column X, incoming Vstar, coarse Ustar). Decode with the
original actual siteEquiv and centered reindex, not a substitute
lattice equivalence. The final physical raw closure is formed
only after collecting the complete assigned record. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairReferenceCell851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

inductive ActualOldPhysicalRead432 (n m:ℕ) where
  | raw (e:Link n)
  | column (e:Link n)
  | incoming (e:Link n)
  | coarse (e:Link m)
  | fineSite (x:Site n)
  | coarseSite (x:Site m)

namespace ActualOldPhysicalRead432

def rawRead:ActualOldPhysicalRead432 n m→Option (Link n)
  | .raw e=>some e
  | _=>none
def columnRead:ActualOldPhysicalRead432 n m→Option (Link n)
  | .column e=>some e
  | _=>none
def incomingRead:ActualOldPhysicalRead432 n m→Option (Link n)
  | .incoming e=>some e
  | _=>none
def coarseRead:ActualOldPhysicalRead432 n m→Option (Link m)
  | .coarse e=>some e
  | _=>none

def fineSiteRead:ActualOldPhysicalRead432 n m→Option (Site n)
  | .fineSite x=>some x
  | _=>none
def coarseSiteRead:ActualOldPhysicalRead432 n m→Option (Site m)
  | .coarseSite x=>some x
  | _=>none

def fineSiteSet (r:List (ActualOldPhysicalRead432 n m)):Finset (Site n):=
  (r.filterMap fineSiteRead).toFinset
def coarseSiteSet (r:List (ActualOldPhysicalRead432 n m)):Finset (Site m):=
  (r.filterMap coarseSiteRead).toFinset

def rawSet (r:List (ActualOldPhysicalRead432 n m)):Finset (Link n):=
  (r.filterMap rawRead).toFinset
def columnSet (r:List (ActualOldPhysicalRead432 n m)):Finset (Link n):=
  (r.filterMap columnRead).toFinset
def incomingSet (r:List (ActualOldPhysicalRead432 n m)):Finset (Link n):=
  (r.filterMap incomingRead).toFinset
def coarseSet (r:List (ActualOldPhysicalRead432 n m)):Finset (Link m):=
  (r.filterMap coarseRead).toFinset

/-- Extra raw/held reads from actual marked/guard/ratio rows
remain on this SAME complete physical record. No implied missing
guard registration from numerical Link roles. -/
def fullRawSet {FineCell:Type}(r:List (ActualOldPhysicalRead432 n m))
    (F:ActualAuxiliaryForestPaths n)
    (CF:CellComplex (n:=n)(Cell:=FineCell))(guardRaw:Finset (Link n)):Finset (Link n):=
  actualOldCompleteRawReadUnion432 F CF (rawSet r∪guardRaw) (columnSet r) (incomingSet r)

def fullCoarseSet {CoarseCell:Type}(r:List (ActualOldPhysicalRead432 n m))
    (L:ℕ)(CC:CellComplex (n:=m)(Cell:=CoarseCell))(guardCoarse:Finset (Link m)):
    Finset (Link m):=
  guardCoarse∪((coarseSet r).biUnion (fun e=>CC.closure (CC.owns e)))∪
    ((columnSet r).biUnion (actualOldColumnCoarseReads432 L CC))

end ActualOldPhysicalRead432

section ActualOldFirst
variable {N M:ℕ+}{I R FineCell CoarseCell:Type}
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)

/-- Direct actual old held first bundle with read callbacks fixed
to the true original native physical links and proper role.
actualOldFirstHeldSameXAll applies the existing centered read
reindex exactly once, prior to these callbacks. -/
def actualOldFirstHeldReadToken432
    (s:ActualSmoothOccupiedStep)(cutC:Paper.Lattice M)
    (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (η K a:ℝ)(Gout:ActualOrdinaryStationaryData M)(wave:ℂ)(z:A.used→ℝ):
    ActualOrdinaryCumulativeHeldBundle N M (ActualOldPhysicalRead432 N.val M.val):=
  actualOldFirstHeldSameXAll432 A s cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a
    (fun e=>[.column ((siteEquiv N A.cut).symm e.1,e.2)])
    (fun e=>[.incoming ((siteEquiv N A.cut).symm e.1,e.2)])
    (fun e=>[.coarse ((siteEquiv M cutC).symm e.1,e.2)])
    Gout wave z

end ActualOldFirst
end
end Step17Source.Occupied.Marked
