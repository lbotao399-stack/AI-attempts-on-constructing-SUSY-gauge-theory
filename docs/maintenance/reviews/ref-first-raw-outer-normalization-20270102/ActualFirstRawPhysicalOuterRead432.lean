import ActualFirstRawAugmentedReferenceLaw432
import ActualOccupiedInstructionPhysicalAllocation432
import Step05ActualFirstCompleteThreeGridRead432
import Step05ActualFirstRepairReadCallbacks432

/-! Actual first raw(2N) and output(M) repair/reference read
registration before physical augmented graph ownership.
The instruction period is the physical native side; its marks
use the original auxiliary scaled 384*n grid. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairedGaugeFrame851
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualRepairInstructionOrbit851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero N.val:=⟨N.ne_zero⟩

def firstRawInstructionProjection432(x:NativeSite (N*2).val):NativeSite M.val:=
  compoundNativeParent N M L cutN (siteEquiv (N*2) cutF (fromNativeSite x))

/-- Complete actual native raw repair frames at both stored-link
endpoints. The frame read source is the true original owner closure
and additional exact fitted/negative record reads, not only MID
endpoints or nonzero numerical values. -/
def firstRawRepairFrameSites432(E:Finset (Link (N*2).val)):Finset (XuGap.ActualFiniteSU2OverlapU01.Site (N*2).val):=
  E.biUnion fun e=>{e.1,advance e.1 e.2}

def firstCoarseRepairFrameSites432(E:Finset (Link M.val)):Finset (XuGap.ActualFiniteSU2OverlapU01.Site M.val):=
  E.biUnion fun e=>{e.1,advance e.1 e.2}

/-- Exact reference keys: frozen raw Haar and predictor tag law
are original; distinct raw-fine and coarse repair frames are
literal native Haar keys, never an extra MID frame sample. -/
def firstRawCompleteReferenceKeys432
    (old:Finset (ActualReferenceKey N M))
    (rawRepair:Finset (Link (N*2).val))(coarseRepair:Finset (Link M.val))
    (extraRawFrame:Finset (XuGap.ActualFiniteSU2OverlapU01.Site (N*2).val))(extraCoarseFrame:Finset (XuGap.ActualFiniteSU2OverlapU01.Site M.val)):
    Finset (ActualFirstRawOccupiedReferenceKey432 N M):=by
  classical
  exact old.image Sum.inl ∪
    ((firstRawRepairFrameSites432 N rawRepair∪extraRawFrame).image fun x=>Sum.inr (.inl x))∪
    ((firstCoarseRepairFrameSites432 M coarseRepair∪extraCoarseFrame).image fun x=>Sum.inr (.inr x))

/-- The existing physical repair locality, with actual local
Haar frame equality on every endpoint of the SAME owner
closure, not a global common fixed gauge-frame assumption. -/
theorem firstActualRepairFrameLocal432 {m:ℕ}[NeZero m]{Cell:Type}
    (C:CellComplex (n:=m)(Cell:=Cell))(U V:Config m)(G G':XuGap.ActualFiniteSU2OverlapU01.Site m→SU2)
    (a:ℝ)(fit fit':Cell→XuGap.ActualFiniteSU2OverlapU01.Site m→SU2)(e:Link m)
    (hU:∀l∈C.closure (C.owns e),U l=V l)
    (hG:∀l∈C.closure (C.owns e),G l.1=G' l.1 ∧
      G (advance l.1 l.2)=G' (advance l.1 l.2))
    (hf:fit (C.owns e) e.1=fit' (C.owns e) e.1)
    (hg:fit (C.owns e) (advance e.1 e.2)=fit' (C.owns e) (advance e.1 e.2)):
    actualOccupiedReferenceField U G C a fit e=
      actualOccupiedReferenceField V G' C a fit' e:=by
  have hGU:∀l∈C.closure (C.owns e),gaugeFrame G U l=gaugeFrame G' V l:=by
    intro l hl
    simp only [gaugeFrame,hU l hl,(hG l hl).1,(hG l hl).2]
  have hp:=actualReferencePassLocal432 C (gaugeFrame G U) (gaugeFrame G' V)
    (C.owns e) a hGU
  have hr:repairedReference C (gaugeFrame G U) a fit e=
      repairedReference C (gaugeFrame G' V) a fit' e:=by
    unfold repairedReference
    by_cases hpass:passes C (gaugeFrame G U) (C.owns e) a
    · rw [if_pos hpass,if_pos (hp.mp hpass),hGU e (C.ownedMem e)]
    · rw [if_neg hpass,if_neg (fun x=>hpass (hp.mpr x)),hf,hg]
  unfold actualOccupiedReferenceField gaugeFrame
  rw [hr,(hG e (C.ownedMem e)).1,(hG e (C.ownedMem e)).2]

variable {V:Type*}[Fintype V]
variable (D:V→ActualOutputDecoratedRead N M)
variable (ref:V→Finset (ActualFirstRawOccupiedReferenceKey432 N M))
variable (centersFine centersCoarse:V→Finset Index)(rF rC:ℕ)

local notation "πf" => firstRawInstructionProjection432 N M L cutF cutN
local notation "hf" => actualRecordCentresNative (n:=(N*2).val) centersFine
local notation "hc" => actualRecordCentresNative (n:=M.val) centersCoarse

/-- The ORIGINAL required instruction separation halo is
added in each OWN native lattice before projection. These
centers are actual complete producer query centers, including
negative and guarded reads; not newly sampled instruction sites. -/
def actualFirstRawOuterDecoratedRead432(v:V):ActualOutputDecoratedRead N M:=
  {D v with output:=(D v).output ∪
    (ref v).image (actualFirstRawOccupiedReferenceAnchor432 N M L cutF cutN)∪
    ((actualInstructionReadHalo hf (3*384*rF) v).image πf)∪
    (actualInstructionReadHalo hc (3*384*rC) v)}

theorem firstRawOuterFineHalo432(v:V):
    ((actualInstructionReadHalo hf (3*384*rF) v).image πf)⊆
      projectedDecoratedSupport N M L cutN
        (actualFirstRawOuterDecoratedRead432 N M L cutF cutN D ref centersFine centersCoarse rF rC v):=by
  intro x hx
  apply actualProjectedOutputReadMem
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)

theorem firstRawOuterCoarseHalo432(v:V):
    (actualInstructionReadHalo hc (3*384*rC) v).image (id:NativeSite M.val→NativeSite M.val)⊆
      projectedDecoratedSupport N M L cutN
        (actualFirstRawOuterDecoratedRead432 N M L cutF cutN D ref centersFine centersCoarse rF rC v):=by
  intro x hx
  apply actualProjectedOutputReadMem
  exact Finset.mem_union_right _ (by simpa using hx)

theorem firstRawOuterReferenceAnchor432(v:V)(k:ActualFirstRawOccupiedReferenceKey432 N M)
    (hk:k∈ref v):
    actualFirstRawOccupiedReferenceAnchor432 N M L cutF cutN k∈
      projectedDecoratedSupport N M L cutN
        (actualFirstRawOuterDecoratedRead432 N M L cutF cutN D ref centersFine centersCoarse rF rC v):=by
  apply actualProjectedOutputReadMem
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,hk,rfl⟩)))

variable {C:Type*}[Fintype C][DecidableEq C]
variable (owner:V→C)
local notation "D1" => actualFirstRawOuterDecoratedRead432 N M L cutF cutN D ref centersFine centersCoarse rF rC
variable (hp:∀v u,owner v=owner u↔(actualProjectedDecoratedComponents N M L cutN D1).Reachable v u)
variable (hnf:2*(384*rF)<(N*2).val)(hnc:2*(384*rC)<M.val)

/-- Exact physical allocation from actual centers and required
halo in true RAW native fine and true independent coarse fields.
No arbitrary cycle mask supplied by user. -/
def actualFirstRawFineCycleAllocation432:=
  actualPhysicalCycleAllocation N M L cutN D1 πf owner centersFine rF hp
    (firstRawOuterFineHalo432 N M L cutF cutN D ref centersFine centersCoarse rF rC) hnf

def actualFirstRawCoarseCycleAllocation432:=
  actualPhysicalCycleAllocation N M L cutN D1 (id:NativeSite M.val→NativeSite M.val)
    owner centersCoarse rC hp
    (firstRawOuterCoarseHalo432 N M L cutF cutN D ref centersFine centersCoarse rF rC) hnc

def actualFirstRawFineAuxAllocation432:=
  actualAuxComponentMask (n:=(N*2).val) owner centersFine rF
def actualFirstRawCoarseAuxAllocation432:=
  actualAuxComponentMask (n:=M.val) owner centersCoarse rC

end Step17Source.Occupied.Marked.OlderReferenceFirst
