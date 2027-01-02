import ActualFirstNativeMIDCore432
import ActualOldNativeGraphAlignedFineReadCore432
/-! Original FIRST repaired pair, actual raw 2N field is repaired
BEFORE true hard MID product Q_h. Same scheduled finite cell
selection and original physical Haar frame convention; two distinct
MID clip fields use the same RAW auxiliary undo frame. The P0\ncommon aligned field uses raw MID for outer undo and repaired\nMID for inner frame, exactly corrected first source p189. No ordinary
one-grid repaired V substitution. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualReplicaParent851
noncomputable section
set_option quotPrecheck false
variable (N M:ℕ+) (cutF:Paper.Lattice (N*2)) (cutN:Paper.Lattice N)
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : NeZero (N*2).val := ⟨(N*2).ne_zero⟩
variable {FineCell CoarseCell:Type}
variable (CF:CellComplex (n := (N*2).val) (Cell := FineCell))
variable (CC:CellComplex (n := M.val) (Cell := CoarseCell))
variable (gf:Site (N*2).val → SU2) (gc:Site M.val → SU2)
variable (aF aC:ℝ) (RF RC:ℕ → ℝ) (rankF:FineCell → ℕ) (rankC:CoarseCell → ℕ)
variable (netF:FineCell → List (Site (N*2).val → SU2)) (netC:CoarseCell → List (Site M.val → SU2))
variable (KF KC:ℕ)

def actualFirstNativeScheduledReferenceMID432(U:Config (N*2).val):Config N.val := 
  actualFirstNativeMID432 N cutF cutN
    (actualOldNativeGraphScheduledReference432 U (fun x=>(gf x)⁻¹) CF aF RF rankF netF KF)

def actualFirstNativeScheduledReferenceCoarse432(W:Config M.val):Config M.val := 
  actualOldNativeGraphScheduledReference432 W (fun x=>(gc x)⁻¹) CC aC RC rankC netC KC

def actualFirstNativeScheduledHeldPair432(L:ℕ) (U:Config (N*2).val) (W:Config M.val)
    (forest:ActualAuxiliaryForestPaths N.val) (d0:ℝ) (χ:ℝ → ℝ):ActualOldNativeHeldPair432 N.val M.val := 
  let Vs := actualFirstNativeScheduledReferenceMID432 N cutF cutN CF gf aF RF rankF netF KF U
  let Us := actualFirstNativeScheduledReferenceCoarse432 M CC gc aC RC rankC netC KC W
  let Vraw := actualFirstNativeMID432 N cutF cutN U
  ⟨Vs,Us,actualOldNativeGraphAlignedFine432 L Us Vraw Vs forest d0 χ,
    actualOldNativeGraphAlignedFine432 L Us Vraw Vraw forest d0 χ⟩

def actualFirstNativeScheduledReferenceMIDReads432(e:Link N.val):Finset (Link (N*2).val) := 
  (actualFirstMIDHardReadSet432 N cutF cutN e).biUnion (fun q=>CF.closure (CF.owns q))

theorem actualFirstNativeScheduledReferenceMIDReadEq432(U V:Config (N*2).val) (e:Link N.val)
    (h:∀q∈actualFirstNativeScheduledReferenceMIDReads432 N cutF cutN CF e,U q=V q):
    actualFirstNativeScheduledReferenceMID432 N cutF cutN CF gf aF RF rankF netF KF U e=
      actualFirstNativeScheduledReferenceMID432 N cutF cutN CF gf aF RF rankF netF KF V e := by
  unfold actualFirstNativeScheduledReferenceMID432
  apply actualFirstNativeMIDReadEq432
  intro q hq
  apply actualOldNativeGraphScheduledReferenceReadEq432
  intro l hl
  exact h l (Finset.mem_biUnion.mpr ⟨q,hq,hl⟩)

theorem actualFirstNativeScheduledReferenceCoarseReadEq432(W W':Config M.val) (e:Link M.val)
    (h:∀q∈CC.closure (CC.owns e),W q=W' q):
    actualFirstNativeScheduledReferenceCoarse432 M CC gc aC RC rankC netC KC W e=
      actualFirstNativeScheduledReferenceCoarse432 M CC gc aC RC rankC netC KC W' e := by
  exact actualOldNativeGraphScheduledReferenceReadEq432 W W' (fun x=>(gc x)⁻¹)
    CC aC RC rankC netC KC e h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeScheduledReferenceMIDReadEq432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeScheduledReferenceCoarseReadEq432
