import ActualOldOrdinarySupportRecordCore432

/- Exact original physical read-token declarations: raw, column, incoming and coarse links, fine and coarse sites. Full physical read closure is a separate literal source. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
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

end ActualOldPhysicalRead432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldPhysicalRead432
#print axioms Step17Source.Occupied.Marked.ActualOldPhysicalRead432.rawSet
#print axioms Step17Source.Occupied.Marked.ActualOldPhysicalRead432.coarseSet
