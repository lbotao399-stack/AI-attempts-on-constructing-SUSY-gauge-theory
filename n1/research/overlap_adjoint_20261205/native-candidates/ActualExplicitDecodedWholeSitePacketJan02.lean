import ActualExplicitGlobalWholeSiteAdmissionJan02
import B7ActualOldWholeSitePotentialMatchingActual432
import B7ActualOldWholeSiteActualClassOrdinal432

/-! Literal original geometric decode for the physical branch.
The complete tensor record is obtained from original numbered
legs, actual O/C assignment and original registry, not a new
arbitrary numeric TensorLabel. Native dependency replay pending. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualWickGeneratedBase851 XuGap.ActualWickOrderedRecords851
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
noncomputable section
variable {N M:ℕ+}{Read Leg Owner:Type}
  [Fintype Leg][DecidableEq Leg][LinearOrder Leg]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (W:ActualOldResolvedWick432 N M Read)(w:ActualOldResolvedWickExternal432 W)
local notation "O"=>actualOldResolvedOpen432 W
local notation "C"=>actualOldResolvedPair432 W
variable {k:ℕ}(key:Fin k↪ActualSlots (Slot N.val))(leg:Fin k≃Leg)
variable (d:ActualPhysicalAssignment key O.bank C.bank)
variable (t:WickRecord (Fin k))(ht:t∈actualOrderedRecordRoster k)
variable (hm:generatedMatch t d)
local notation "matchReceipt"=>actualOldGeometricDecodedMatchingFromGenerated432 W key d t ht hm
-- actual original fixed owner and source registries, not invented from a
-- coordinate's artificial send direction
variable (owner:Leg→Owner)(ownReads:Leg→List Read)(guardReads:Owner→List Read)
variable (eligible:Owner→Prop)
local notation "Rec"=>actualOldDecodeWholeSiteTensor432 W w key leg d matchReceipt owner ownReads guardReads eligible
variable (own:ActualSlots (Slot N.val)→Option Owner)
variable (hOwner:∀i,own (key i)=some (owner (leg i)))
variable (hRead:∀i,v∈actualAssignedSlotReadList432 key O.bank C.bank O.reads C.reads
      (fun s=>[]) (fun s=>[]) i (d i)→
        v∈ownReads (leg i)∨∃j p,Rec.deco (leg i)=.paired j p∧v∈ownReads j)

def actualExplicitDecodedWholeSitePacketJan02 (other:Prop):
    ActualExplicitWholeSiteAdmissionPacketJan02 (Owner:=Owner) key
      O.bank C.bank O.reads C.reads d where
  Leg:=Leg
  finiteLeg:=inferInstance
  decLeg:=inferInstance
  OGeom:=ActualOldFullGeometricOpenPath432 W
  PGeom:=ActualOldFullGeometricPairPath432 W
  tensor:=Rec
  resolution:=actualOldDecodeWholeSiteResolution432 W w key leg d matchReceipt
    owner ownReads guardReads eligible own hOwner hRead
  other:=other

theorem actualExplicitDecodedWholeSiteJointJan02:
    Rec.jointMatching:=
  actualOldDecodeWholeSiteJointMatching432 W w key leg d matchReceipt
    owner ownReads guardReads eligible

variable (hMixed:∀i j p,d i=.inr (.inl ⟨j,p⟩)→
    actualSide (key i)≠actualSide (key j)→leg i<leg j)
local notation "site"=>fun l:Leg=>actualOldWholeSiteThreeListSlot432 (key (leg.symm l))

/-- Actual potential enumeration membership for this exact
numbered generated assignment. No new independent choice. -/
theorem actualExplicitDecodedWholeSitePotentialMemberJan02:
    actualOldPotentialDecode432 W w key leg d matchReceipt hMixed∈
      actualOldWholeSiteValidPotentialAssignments432 W site:=
  actualOldPotentialMemberFromOriginal432 W w key leg d matchReceipt hMixed

end

section GraphRegistry
variable {A B:Type}[DecidableEq A][DecidableEq B]
variable (S:Finset A)(g:A→B)

/-- Register the deterministic geometric decode as part of
the actual branch data, not an independently enumerated
tensor occurrence. Original A labels remain in full. -/
def actualExplicitDecodeGraphJan02:Finset(A×B):=
  S.map ⟨fun a=>(a,g a),fun _ _ h=>congrArg Prod.fst h⟩

theorem actualExplicitDecodeGraph_memJan02(a:A)(b:B):
    (a,b)∈actualExplicitDecodeGraphJan02 S g↔a∈S∧b=g a:=by
  simp [actualExplicitDecodeGraphJan02,Finset.mem_map,Prod.mk.injEq,eq_comm]

theorem actualExplicitDecodeGraph_cardJan02:
    (actualExplicitDecodeGraphJan02 S g).card=S.card:=by
  simp [actualExplicitDecodeGraphJan02]

theorem actualExplicitDecodeGraph_sumJan02{R:Type}[AddCommMonoid R](f:A×B→R):
    ∑q∈actualExplicitDecodeGraphJan02 S g,f q=∑a∈S,f(a,g a):=by
  simp [actualExplicitDecodeGraphJan02,Finset.sum_map]

end GraphRegistry
end Step17Source.Occupied.Marked
