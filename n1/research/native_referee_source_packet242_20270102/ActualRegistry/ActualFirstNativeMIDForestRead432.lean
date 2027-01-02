import ActualFirstNativeMIDReadEqOfClosure432
import ActualOldNativeGraphAlignedFineReadCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable (N M:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (forest:ActualAuxiliaryForestPaths N.val)(L:ℕ)
def actualFirstNativeMIDForestRawReads432(e:Link N.val):Finset (Link (N*2).val):=
  (actualOldColumnRawReads432 forest e).biUnion (actualFirstMIDHardReadSet432 N cutF cutN)
def actualFirstNativeMIDForestClosureReads432(reads:Link (N*2).val→Finset (Link (N*2).val))(e:Link N.val):Finset (Link (N*2).val):=
  (actualOldColumnRawReads432 forest e).biUnion (fun q=>(actualFirstMIDHardReadSet432 N cutF cutN q).biUnion reads)
def actualFirstNativeMIDForestCoarseReads432(reads:Link M.val→Finset (Link M.val))(e:Link N.val):Finset (Link M.val):=
  if crosses L e.1 e.2 then reads (physicalParent L e.1,e.2) else ∅
variable (U U' V V':Config (N*2).val)(W W' C C':Config M.val)
variable (reads:Link (N*2).val→Finset (Link (N*2).val))(coarseReads:Link M.val→Finset (Link M.val))
variable (hV:∀q,(∀r∈reads q,U r=U' r)→V q=V' q)
variable (hC:∀q,(∀r∈coarseReads q,W r=W' r)→C q=C' q)
variable (hMem:∀q,q∈reads q)(d0:ℝ)(χ:ℝ→ℝ)
local notation "Vr" =>actualFirstNativeMID432 N cutF cutN
include hV hC hMem in
theorem actualFirstNativeMIDForestVfReadEq432(e:Link N.val)
    (hU:∀q∈actualFirstNativeMIDForestClosureReads432 N cutF cutN forest reads e,U q=U' q)
    (hW:∀q∈actualFirstNativeMIDForestCoarseReads432 N M L coarseReads e,W q=W' q):
    actualOldNativeGraphAlignedFine432 L C (Vr U) (Vr V) forest d0 χ e=
      actualOldNativeGraphAlignedFine432 L C' (Vr U') (Vr V') forest d0 χ e:=by
  apply actualOldNativeGraphAlignedFineReadEq432
  · intro q hq
    apply actualFirstNativeMIDReadEq432
    intro l hl
    exact hU l (Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_biUnion.mpr ⟨l,hl,hMem l⟩⟩)
  · intro q hq
    apply actualFirstNativeMIDReadEqOfClosure432 N cutF cutN U U' V V' reads hV
    intro l hl
    exact hU l (Finset.mem_biUnion.mpr ⟨q,hq,hl⟩)
  · intro he
    apply hC
    intro l hl
    exact hW l (by simpa only [actualFirstNativeMIDForestCoarseReads432,if_pos he] using hl)
include hC in
theorem actualFirstNativeMIDForestVcolumnReadEq432(e:Link N.val)
    (hU:∀q∈actualFirstNativeMIDForestRawReads432 N cutF cutN forest e,U q=U' q)
    (hW:∀q∈actualFirstNativeMIDForestCoarseReads432 N M L coarseReads e,W q=W' q):
    actualOldNativeGraphAlignedFine432 L C (Vr U) (Vr U) forest d0 χ e=
      actualOldNativeGraphAlignedFine432 L C' (Vr U') (Vr U') forest d0 χ e:=by
  have hv:∀q∈actualOldColumnRawReads432 forest e,Vr U q=Vr U' q:=by
    intro q hq
    apply actualFirstNativeMIDReadEq432
    intro l hl
    exact hU l (Finset.mem_biUnion.mpr ⟨q,hq,hl⟩)
  exact actualOldNativeGraphAlignedFineReadEq432 L C C' (Vr U) (Vr U') (Vr U) (Vr U') forest d0 χ e hv hv
    (fun he=>hC _ (fun l hl=>hW l (by simpa only [actualFirstNativeMIDForestCoarseReads432,if_pos he] using hl)))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeMIDForestVfReadEq432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeMIDForestVcolumnReadEq432
