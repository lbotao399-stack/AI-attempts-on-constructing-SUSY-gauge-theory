import ActualFirstNativeScheduledHeldPair432
/-! Exact first W1 raw physical support of MID clipped/undo fields.
P0 outer undo uses actual RAW MID, while inner frame uses\nrepaired MID. Since CF.ownedMem retains each raw stored link,\nthe complete repaired raw roster already contains raw path reads.\nThe auxiliary forest lives on N, and every MID stored path is
lifted by both actual raw 2N hard halves. Repaired MID additionally
uses the genuine raw cell closure at both stored hard reads. Coarse
copy reads from MID's true soft parent, not raw doubled coordinates. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
noncomputable section
set_option quotPrecheck false
variable (N M:ℕ+) (cutF:Paper.Lattice (N*2)) (cutN:Paper.Lattice N)
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : NeZero (N*2).val := ⟨(N*2).ne_zero⟩
variable {FineCell CoarseCell:Type}
variable (CF:CellComplex (n := (N*2).val) (Cell := FineCell))
variable (CC:CellComplex (n := M.val) (Cell := CoarseCell))
variable (forest:ActualAuxiliaryForestPaths N.val) (L:ℕ)

def actualFirstNativeVfRawReads432(e:Link N.val):Finset (Link (N*2).val) := 
  (actualOldColumnRawReads432 forest e).biUnion
    (actualFirstNativeScheduledReferenceMIDReads432 N cutF cutN CF)
def actualFirstNativeVcolumnRawReads432(e:Link N.val):Finset (Link (N*2).val) := 
  (actualOldColumnRawReads432 forest e).biUnion (actualFirstMIDHardReadSet432 N cutF cutN)
def actualFirstNativeMIDColumnHeldReads432(e:Link N.val):Finset (Link M.val) := 
  actualOldColumnCoarseReads432 L CC e

variable (gf:Site (N*2).val → SU2) (gc:Site M.val → SU2)
variable (aF aC:ℝ) (RF RC:ℕ → ℝ) (rankF:FineCell → ℕ) (rankC:CoarseCell → ℕ)
variable (netF:FineCell → List (Site (N*2).val → SU2)) (netC:CoarseCell → List (Site M.val → SU2))
variable (KF KC:ℕ) (d0:ℝ) (χ:ℝ → ℝ)
variable (U U':Config (N*2).val) (W W':Config M.val)
local notation "PairAt" => fun U W=>actualFirstNativeScheduledHeldPair432 N M cutF cutN CF CC gf gc
  aF aC RF RC rankF rankC netF netC KF KC L U W forest d0 χ
local notation "Vs" => actualFirstNativeScheduledReferenceMID432 N cutF cutN CF gf aF RF rankF netF KF
local notation "Us" => actualFirstNativeScheduledReferenceCoarse432 M CC gc aC RC rankC netC KC
local notation "Vr" => actualFirstNativeMID432 N cutF cutN

theorem actualFirstNativeScheduledPairVstarReadEq432(e:Link N.val)
    (h:∀q∈actualFirstNativeScheduledReferenceMIDReads432 N cutF cutN CF e,U q=U' q):
    (PairAt U W).Vstar e=(PairAt U' W').Vstar e := 
  actualFirstNativeScheduledReferenceMIDReadEq432 N cutF cutN CF gf aF RF rankF netF KF U U' e h

theorem actualFirstNativeScheduledPairUstarReadEq432(e:Link M.val)
    (h:∀q∈CC.closure (CC.owns e),W q=W' q):
    (PairAt U W).Ustar e=(PairAt U' W').Ustar e := 
  actualFirstNativeScheduledReferenceCoarseReadEq432 M CC gc aC RC rankC netC KC W W' e h

theorem actualFirstNativeScheduledPairVfReadEq432(e:Link N.val)
    (h:∀q∈actualFirstNativeVfRawReads432 N cutF cutN CF forest e,U q=U' q)
    (hc:∀q∈actualFirstNativeMIDColumnHeldReads432 N M CC L e,W q=W' q):
    (PairAt U W).Vf e=(PairAt U' W').Vf e := by
  have hv:∀q∈actualOldColumnRawReads432 forest e,Vs U q=Vs U' q := by
    intro q hq
    apply actualFirstNativeScheduledReferenceMIDReadEq432
    intro l hl
    exact h l (Finset.mem_biUnion.mpr ⟨q,hq,hl⟩)
  have hvr:∀q∈actualOldColumnRawReads432 forest e,Vr U q=Vr U' q := by
    intro q hq
    apply actualFirstNativeMIDReadEq432
    intro l hl
    exact h l (Finset.mem_biUnion.mpr ⟨q,hq,
      Finset.mem_biUnion.mpr ⟨l,hl,CF.ownedMem l⟩⟩)
  have hu:crosses L e.1 e.2 → Us W (physicalParent L e.1,e.2)=Us W' (physicalParent L e.1,e.2) := by
    intro he
    apply actualFirstNativeScheduledReferenceCoarseReadEq432
    intro l hl
    apply hc l
    simpa only [actualFirstNativeMIDColumnHeldReads432,actualOldColumnCoarseReads432,if_pos he] using hl
  exact actualOldNativeGraphAlignedFineReadEq432 L (Us W) (Us W') (Vr U) (Vr U') (Vs U) (Vs U') forest d0 χ e hvr hv hu

theorem actualFirstNativeScheduledPairVcolumnReadEq432(e:Link N.val)
    (h:∀q∈actualFirstNativeVcolumnRawReads432 N cutF cutN forest e,U q=U' q)
    (hc:∀q∈actualFirstNativeMIDColumnHeldReads432 N M CC L e,W q=W' q):
    (PairAt U W).Vcolumn e=(PairAt U' W').Vcolumn e := by
  have hv:∀q∈actualOldColumnRawReads432 forest e,Vr U q=Vr U' q := by
    intro q hq
    apply actualFirstNativeMIDReadEq432
    intro l hl
    exact h l (Finset.mem_biUnion.mpr ⟨q,hq,hl⟩)
  have hu:crosses L e.1 e.2 → Us W (physicalParent L e.1,e.2)=Us W' (physicalParent L e.1,e.2) := by
    intro he
    apply actualFirstNativeScheduledReferenceCoarseReadEq432
    intro l hl
    apply hc l
    simpa only [actualFirstNativeMIDColumnHeldReads432,actualOldColumnCoarseReads432,if_pos he] using hl
  exact actualOldNativeGraphAlignedFineReadEq432 L (Us W) (Us W') (Vr U) (Vr U') (Vr U) (Vr U') forest d0 χ e hv hv hu
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeScheduledPairVstarReadEq432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeScheduledPairUstarReadEq432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeScheduledPairVfReadEq432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeScheduledPairVcolumnReadEq432
