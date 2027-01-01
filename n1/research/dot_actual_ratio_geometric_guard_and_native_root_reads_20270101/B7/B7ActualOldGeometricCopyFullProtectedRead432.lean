import B7ActualOldWholeSiteCompleteGuardFullRaw432
import B7ActualOldRHSXiPhysicalReadAttachment432
import ActualOldWholeSiteTensorRelabelAdmitted432

/-! The actual literal geometric owner's read roster, not the
artificial coordinate sender, determines complete prior E input
stencil and both protectors. All true previous E flag reads,
RHS raw/repair/tree closure and original output/aux metadata
remain. Actual short rectangle and original base cover selection
are genuine geometry receipts. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualOrdinaryProjectedComponentWindow851
noncomputable section
variable {N M:ℕ+}{Leg Owner OPath PPath E Seed:Type}
  [Fintype Leg][DecidableEq Leg][DecidableEq Owner]
  [DecidableEq E][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
variable (G:ActualOldWholeSiteTensorRecord432 N.val M.val Leg Owner OPath PPath Read)

/-- All original leg-own path reads and original owner guard
list, with physical owner fixed in the geometric record.
Dependency closure can union repeated reads; no numerical
coefficient or number of factors is altered. -/
def actualOldWholeSiteGeometricOwnerReadList432(k:Owner):List Read:=
  G.guardReads k++
    ((Finset.univ.filter fun i:Leg=>G.owner i=k).toList.flatMap G.ownReads)

theorem actualOldWholeSiteGeometricOwnerReadSet432(k:Owner):
    (actualOldWholeSiteGeometricOwnerReadList432 G k).toFinset=
      actualOldWholeSiteTensorOwnerReadSet432 G k:=by
  classical
  ext x
  simp [actualOldWholeSiteGeometricOwnerReadList432,actualOldWholeSiteTensorOwnerReadSet432,
    Finset.mem_biUnion,List.mem_flatMap]

variable (mult:E→ℕ)
local notation "Copy"=>Σe:E,Fin(mult e)
variable (copyOwner:Copy→Owner)
variable (ownSupport:Copy→Finset (Site N.val))
variable (baseRaw:Copy→Finset (Link N.val))(baseCoarse:Copy→Finset (Link M.val))
variable (RF:ActualOldRHSRepairInstruction432 (n:=N.val))
variable (RC:ActualOldRHSRepairInstruction432 (n:=M.val))
variable (forest:ActualAuxiliaryForestPaths N.val)(L:ℕ)

local notation "rs" c=>actualOldWholeSiteGeometricOwnerReadList432 G (copyOwner c)
local notation "r0" c=>baseRaw c∪actualOldOccupiedIncomingGoodReads432 (ownSupport c)

/-- True complete possible fine U arguments of original E and
every geometric owned O/C/test source, after original direct
RHS physical dependency expansion. Raw support of old E's
own true good predicate includes all incident plaquette links. -/
def actualOldGeometricCopyFullRaw432(c:Copy):Finset (Link N.val):=
  actualOldRHSCompleteFineRawRead432 RF forest (rs c) (r0 c)

def actualOldGeometricCopyFullCoarse432(c:Copy):Finset (Link M.val):=
  actualOldRHSCompleteCoarseRawRead432 RC L (rs c) (baseCoarse c)

variable (xiF:Link N.val→Finset (NativeSite N.val))
variable (xiC:Link M.val→Finset (NativeSite M.val))
variable (base:Copy→ActualOrdinaryDecoratedRead N.val M.val)

/-- The exact full original geometric owner's own current
physical stencil, rather than its artificial coordinate sender
record. Preserve previous own base/support and true aux/guard
tests. Coarse held output arguments separately retained. -/
def actualOldGeometricCopyDecorated432(c:Copy):ActualOrdinaryDecoratedRead N.val M.val:=
  actualOldRHSDecorateOwnerRead432 RF RC forest L (rs c) (r0 c)
    (baseCoarse c) xiF xiC (base c)

variable (tree:Link N.val→Bool)
variable (short:Copy→Bool)(rectangle:Copy→Finset (NativeSite M.val))

def actualOldGeometricCopyRemoteRead432:
    ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) mult where
  stencil c:=ordinaryOutputCompleteSupport L
    (actualOldGeometricCopyDecorated432 G mult copyOwner ownSupport baseRaw baseCoarse
      RF RC forest L xiF xiC base c)
  short:=short
  rectangle:=rectangle
  nonTree:=actualOldWholeSiteActualNonTreeInputs432 tree
    (actualOldGeometricCopyFullRaw432 G mult copyOwner ownSupport baseRaw RF forest)

variable (r:ℝ)

/-- Attach the literal nested seed/freezing query support BEFORE
the current physical graph. This corrects any previous graph
where the boundary freeze queries were absent; no unconditional
old graph equality or final output-only halo. -/
def actualOldGeometricCopyRemoteDecorated432(c:Copy):
    ActualOrdinaryDecoratedRead N.val M.val:=
  let R:=actualOldGeometricCopyRemoteRead432 G mult copyOwner ownSupport baseRaw baseCoarse
    RF RC forest L xiF xiC base tree short rectangle
  let B:=actualOldGeometricCopyDecorated432 G mult copyOwner ownSupport baseRaw baseCoarse
    RF RC forest L xiF xiC base c
  {B with outputSupport:=B.outputSupport∪actualOldWholeSiteCompleteRemoteQuery432 L r R c}

end
end Step17Source.Occupied.Marked
