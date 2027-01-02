import ActualFirstNativeThreeGridTokenCore432
import ActualFirstNativeScheduledHeldPairReads432
import ActualOldCurrentReadPacketWindowCore432
/-! FIRST corrected W1's literal token roles live on the actual
MID grid N. Their complete physical raw/held packet is assembled
before original Γ connectivity on doubled raw sites. Raw affine
columns are NOT assigned one-grid parents here. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairReferenceCell851
  XuGap.ActualOrdinaryProjectedComponentWindow851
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
local notation "Tkn" => (ActualOldPhysicalRead432 N.val M.val ⊕ Link N.val)

def actualFirstNativeW1TokenRawReads432:Tkn → Finset (Link (N*2).val)
  | .inl (.raw e)=>actualFirstMIDHardReadSet432 N cutF cutN e
  | .inl (.column e)=>actualFirstNativeVcolumnRawReads432 N cutF cutN forest e
  | .inl (.incoming e)=>actualFirstNativeScheduledReferenceMIDReads432 N cutF cutN CF e
  | .inr e=>actualFirstNativeVfRawReads432 N cutF cutN CF forest e
  | _=>∅
def actualFirstNativeW1TokenHeldReads432:Tkn → Finset (Link M.val)
  | .inl (.column e)=>actualFirstNativeMIDColumnHeldReads432 N M CC L e
  | .inr e=>actualFirstNativeMIDColumnHeldReads432 N M CC L e
  | .inl (.coarse e)=>CC.closure (CC.owns e)
  | _=>∅
def actualFirstNativeW1TokenFineSites432:Tkn → Finset (Site (N*2).val)
  | .inl (.fineSite x)=>{(siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN x))}
  | _=>∅
def actualFirstNativeW1TokenCoarseSites432:Tkn → Finset (NativeSite M.val)
  | .inl (.coarseSite x)=>{toNativeSite x}
  | _=>∅
variable {I:Type}
def actualFirstNativeW1ReadPacket432(r:List Tkn):ActualOldCurrentReadPacket432 (N*2).val M.val I := by
  classical
  exact {
    raw := r.toFinset.biUnion (actualFirstNativeW1TokenRawReads432 N M cutF cutN CF forest)
    held := r.toFinset.biUnion (actualFirstNativeW1TokenHeldReads432 N M CC L) }

theorem actualFirstNativeW1TokenRawMem432(r:List Tkn) (t:Tkn) (ht:t∈r):
    actualFirstNativeW1TokenRawReads432 N M cutF cutN CF forest t⊆
      (actualFirstNativeW1ReadPacket432 (I := I) N M cutF cutN CF CC forest L r).raw := by
  classical
  intro q hq
  exact Finset.mem_biUnion.mpr ⟨t,List.mem_toFinset.mpr ht,hq⟩
theorem actualFirstNativeW1TokenHeldMem432(r:List Tkn) (t:Tkn) (ht:t∈r):
    actualFirstNativeW1TokenHeldReads432 N M CC L t⊆
      (actualFirstNativeW1ReadPacket432 (I := I) N M cutF cutN CF CC forest L r).held := by
  classical
  intro q hq
  exact Finset.mem_biUnion.mpr ⟨t,List.mem_toFinset.mpr ht,hq⟩

variable [Fintype I][DecidableEq I]
def actualFirstNativeW1Decorated432(w:Windows I (Link (N*2).val×Fin 3))
    (r:List Tkn) (D:ActualOrdinaryDecoratedRead (N*2).val M.val):ActualOrdinaryDecoratedRead (N*2).val M.val := by
  classical
  let D0 := actualOldCurrentReadPacketDecorate432 w
    (actualFirstNativeW1ReadPacket432 (I := I) N M cutF cutN CF CC forest L r) D
  exact { D0 with
    base := D0.base∪r.toFinset.biUnion (actualFirstNativeW1TokenFineSites432 N M cutF cutN)
    outputSupport := D0.outputSupport∪r.toFinset.biUnion (actualFirstNativeW1TokenCoarseSites432 N M) }
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeW1TokenRawMem432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeW1TokenHeldMem432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeW1Decorated432
