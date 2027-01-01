import Step05ActualFirstMIDHardReadClosure432
import Step05ActualFirstRepairReadCallbacks432
import ActualOldCompleteUsedReadMarginal432
import ActualOldGlobalComponentOneMarginal432

/-! Actual FIRST three-grid read token closure. Raw physical links
live on 2N; column and independent incoming reads live MID N;
coarse reference on M. Raw held support is computed after actual
role labels and expands both genuine hard halves. No old one-grid
parent/physical raw read substitution. Compatible W's distinct
relative-tree read parser is explicit, not fabricated from X. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairReferenceCell851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

inductive ActualFirstPhysicalRead432 (N M:ℕ+)
  | raw (e:Link (N*2).val)
  | midRaw (e:Link N.val)
  | column (e:Link N.val)
  | incoming (e:Link N.val)
  | compatible (e:Link N.val)
  | coarse (e:Link M.val)
  | rawSite (x:Site (N*2).val)
  | midSite (x:Site N.val)
  | coarseSite (x:Site M.val)

namespace ActualFirstPhysicalRead432
def rawRead:ActualFirstPhysicalRead432 N M→Option(Link(N*2).val)
  | .raw e=>some e
  | _=>none
def midRawRead:ActualFirstPhysicalRead432 N M→Option(Link N.val)
  | .midRaw e=>some e
  | _=>none
def columnRead:ActualFirstPhysicalRead432 N M→Option(Link N.val)
  | .column e=>some e
  | _=>none
def incomingRead:ActualFirstPhysicalRead432 N M→Option(Link N.val)
  | .incoming e=>some e
  | _=>none
def compatibleRead:ActualFirstPhysicalRead432 N M→Option(Link N.val)
  | .compatible e=>some e
  | _=>none
def coarseRead:ActualFirstPhysicalRead432 N M→Option(Link M.val)
  | .coarse e=>some e
  | _=>none
def rawSiteRead:ActualFirstPhysicalRead432 N M→Option(Site(N*2).val)
  | .rawSite x=>some x
  | _=>none
def midSiteRead:ActualFirstPhysicalRead432 N M→Option(Site N.val)
  | .midSite x=>some x
  | _=>none
def coarseSiteRead:ActualFirstPhysicalRead432 N M→Option(Site M.val)
  | .coarseSite x=>some x
  | _=>none
def rawSet(r:List(ActualFirstPhysicalRead432 N M)):= (r.filterMap (rawRead N M)).toFinset
def midRawSet(r:List(ActualFirstPhysicalRead432 N M)):= (r.filterMap (midRawRead N M)).toFinset
def columnSet(r:List(ActualFirstPhysicalRead432 N M)):= (r.filterMap (columnRead N M)).toFinset
def incomingSet(r:List(ActualFirstPhysicalRead432 N M)):= (r.filterMap (incomingRead N M)).toFinset
def compatibleSet(r:List(ActualFirstPhysicalRead432 N M)):= (r.filterMap (compatibleRead N M)).toFinset
def coarseSet(r:List(ActualFirstPhysicalRead432 N M)):= (r.filterMap (coarseRead N M)).toFinset
def rawSiteSet(r:List(ActualFirstPhysicalRead432 N M)):= (r.filterMap (rawSiteRead N M)).toFinset
def midSiteSet(r:List(ActualFirstPhysicalRead432 N M)):= (r.filterMap (midSiteRead N M)).toFinset
def coarseSiteSet(r:List(ActualFirstPhysicalRead432 N M)):= (r.filterMap (coarseSiteRead N M)).toFinset
end ActualFirstPhysicalRead432

/-- Distinct compatible W dependencies are explicitly recorded in
these four actual role sets by the original relative-tree decoder.
It is NOT justified to set these from the raw X or incoming label. -/
structure ActualFirstCompatibleReadExpansion432 where
  raw:Link N.val→Finset(Link(N*2).val)
  midRaw:Link N.val→Finset(Link N.val)
  column:Link N.val→Finset(Link N.val)
  incoming:Link N.val→Finset(Link N.val)
  coarse:Link N.val→Finset(Link M.val)

variable (D:ActualFirstCompatibleReadExpansion432 N M)

def actualFirstExpandedRaw432(r:List(ActualFirstPhysicalRead432 N M)):Finset(Link(N*2).val):=
  ActualFirstPhysicalRead432.rawSet N M r ∪
    (ActualFirstPhysicalRead432.compatibleSet N M r).biUnion D.raw
def actualFirstExpandedMIDRaw432(r:List(ActualFirstPhysicalRead432 N M)):Finset(Link N.val):=
  ActualFirstPhysicalRead432.midRawSet N M r ∪
    (ActualFirstPhysicalRead432.compatibleSet N M r).biUnion D.midRaw
def actualFirstExpandedColumn432(r:List(ActualFirstPhysicalRead432 N M)):Finset(Link N.val):=
  ActualFirstPhysicalRead432.columnSet N M r ∪
    (ActualFirstPhysicalRead432.compatibleSet N M r).biUnion D.column
def actualFirstExpandedIncoming432(r:List(ActualFirstPhysicalRead432 N M)):Finset(Link N.val):=
  ActualFirstPhysicalRead432.incomingSet N M r ∪
    (ActualFirstPhysicalRead432.compatibleSet N M r).biUnion D.incoming
def actualFirstExpandedCoarse432(r:List(ActualFirstPhysicalRead432 N M)):Finset(Link M.val):=
  ActualFirstPhysicalRead432.coarseSet N M r ∪
    (ActualFirstPhysicalRead432.compatibleSet N M r).biUnion D.coarse

variable (cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
variable {FineCell CoarseCell:Type}(F:ActualAuxiliaryForestPaths N.val)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))(L:ℕ)

def actualFirstCompleteMIDRaw432(r:List(ActualFirstPhysicalRead432 N M)):Finset(Link N.val):=
  actualFirstExpandedMIDRaw432 N M D r ∪
    (actualFirstExpandedColumn432 N M D r).biUnion
      (fun e=>(actualFirstXMidReads432 F e).toFinset)

/-- Full physical raw outer read closure. All original guard and
fit-instruction negative queries must already be registered in guardRaw;
they are not inferred from equality of a terminal link value. -/
def actualFirstCompleteRawRead432(r:List(ActualFirstPhysicalRead432 N M))
    (guardRaw:Finset(Link(N*2).val)):Finset(Link(N*2).val):=
  actualFirstExpandedRaw432 N M D r ∪ guardRaw ∪
    (actualFirstCompleteMIDRaw432 N M D F r).biUnion
      (actualFirstMIDHardReadSet432 N cutF cutN) ∪
    ((actualFirstExpandedIncoming432 N M D r).biUnion
      (actualFirstMIDHardReadSet432 N cutF cutN)).biUnion (fun e=>CF.closure (CF.owns e))

def actualFirstCompleteCoarseRead432(r:List(ActualFirstPhysicalRead432 N M))
    (guardCoarse:Finset(Link M.val)):Finset(Link M.val):=
  guardCoarse ∪
    (actualFirstExpandedCoarse432 N M D r).biUnion (fun e=>CC.closure (CC.owns e)) ∪
    (actualFirstExpandedColumn432 N M D r).biUnion
      (actualOldColumnCoarseReads432 L CC)

end
end Step17Source.Occupied.Marked
