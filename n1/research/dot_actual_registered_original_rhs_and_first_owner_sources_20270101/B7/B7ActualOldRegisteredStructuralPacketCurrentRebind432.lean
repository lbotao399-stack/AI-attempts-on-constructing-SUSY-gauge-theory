import ActualOldRegisteredSixEnergyStructuralReads432
import B7ActualOldCurrentGaugeCorePhysicalReads432
import B7ActualOldOptionalCurrentPhysicalReadDispatcher432

/-! Actual corrected old six-row structural field-role packet
to CURRENT original physical raw/copy/held/Q chart. Signed
keys map once to actual stored positive keys. The physical
copied Ubar is the actual centeredReplica of V, so only true
crossing copied links read actual retained coarse bond.
Moving raw Q and analytic min-Q are distinct branches.
No new physical sample or arbitrary raw/copy equality. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualEnergyOccurrence851
noncomputable section
variable {N M:ℕ+}{I:Type}[DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val I
variable (step:ActualOrdinaryHistoryStep)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=N.val)(m:=M.val)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)

def actualOldRawRowEnergyKey432:
    RawRow F B C K→ActualOldSixEnergyKey432 N.val M.val
  | .inl p=>.fine p
  | .inr (.inl b)=>.noise b
  | .inr (.inr (.inl p))=>.coarse p
  | .inr (.inr (.inr (.inl p)))=>.mismatch p
  | .inr (.inr (.inr (.inr (.inl k))))=>.complement k
  | .inr (.inr (.inr (.inr (.inr p))))=>.defect p

def actualOldCopiedActualCoarseRead432(S:Finset (Link N.val)):Finset (Link M.val):=
  (S.filter fun e=>crosses step.L e.1 e.2).image
    (fun e=>(physicalParent step.L e.1,e.2))

/-- Raw predictor reads use the actual shared site/bond tag
branch. Protected short min-Q numerical reads use all actual
pair/connector inputs but no raw fallback values. The original
same branch eligibility/hard/profile tests still belong to
the separate actual guard source. --/
def actualOldStructuralPacketToCurrent432
    (h:ActualFirstSignedChannel432)(analytic:Bool)
    (P:ActualOldRawEnergyReadPacket432 N.val M.val):Packet:=
  let raw:=P.raw.image (actualOldOrdinarySignedNativeStored432 cutF h)
  let copied:=P.copied.image (actualOldOrdinarySignedNativeStored432 cutF h)
  let held:=P.coarse.image (actualOldOrdinarySignedNativeStored432 cutC h)
  let Qs:=P.predictor.image (actualOldOrdinarySignedNativeStored432 cutC h)
  {raw:=raw∪Qs.biUnion (if analytic then actualOldMinQNumericalReads432 G
      else rawBondCompleteReads432 G),
   held:=held∪actualOldCopiedActualCoarseRead432 (M:=M) step copied,
   siteTags:=if analytic then ∅ else actualOldPhysicalLinkEndpoints432 Qs,
   bondTags:=if analytic then ∅ else Qs}

def actualOldCurrentRawEnergyStructuralPacket432
    (R:ℕ)(t tc rsel:ℝ)(h:ActualFirstSignedChannel432)(analytic:Bool)(p:RawRow F B C K):Packet:=
  actualOldStructuralPacketToCurrent432 (I:=I) step cutF cutC G h analytic
    (actualOldSixEnergyStructuralRead432 step R t tc rsel (actualOldRawRowEnergyKey432 p))

/-- Actual copied affine offset uses the SAME structural raw
bare e(Ubar,Qbar,V)−Mcarry(V), with EVERY raw-U key now a
copied link key rather than physical A.rawNative. Qbar uses
actual copied normalized predictor table dependencies; its
complete measured-table physical read roster is supplied
per true physical bond, separate from raw moving Q. -/
def actualOldCopiedAffineOffsetPacket432
    (h:ActualFirstSignedChannel432)(qbarRead:Link M.val→Finset (Link M.val))
    (P:ActualOldRawEnergyReadPacket432 N.val M.val):Packet:=
  let copied:=(P.raw∪P.copied).image (actualOldOrdinarySignedNativeStored432 cutF h)
  let held:=P.coarse.image (actualOldOrdinarySignedNativeStored432 cutC h)
  let Qs:=P.predictor.image (actualOldOrdinarySignedNativeStored432 cutC h)
  {held:=held∪actualOldCopiedActualCoarseRead432 (M:=M) step copied∪Qs.biUnion qbarRead}

end Step17Source.Occupied.Marked
