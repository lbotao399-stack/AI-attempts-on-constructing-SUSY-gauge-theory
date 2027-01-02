import ActualIntrinsicStaticNativeCarrierJan02
import ActualIntrinsicStaticLeafDecodeJan02
import ActualIntrinsicSeedOwnerQueryJan02

/-! One immutable native potential leaf feeds every actual
local compiler input. No separately chosen owner bits,
first/guard/mask/region arrays or complete registry. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.IntrinsicStageJan02
open Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{Key I E K Ticket Mark:Type}
 [Fintype I][Nonempty I][DecidableEq I][Fintype E][DecidableEq E]
 [DecidableEq K][DecidableEq Ticket][Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
local notation "FS"=>Slot N.val
local notation "NS"=>Slot M.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val)
variable [LinearOrder RawSeed][LinearOrder FS][LinearOrder (SignedSlot FS)]
 [LinearOrder NS][LinearOrder (SignedSlot NS)]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)(W0:ActualOldResolvedWick432 N M Read)
variable (D SLog:PathMatrix NS NS)
local notation "Exp"=>ActualStageExponentKey D SLog E
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:NS,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀i:NS,Fintype (SLog.Path i i):=fun i=>SLog.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
local instance : DecidableEq RawSeed:=Classical.decEq _
variable (cut:Exp→ℕ)(Kall:Finset K)(Tall:Finset Ticket)
variable (R d ad bare tail:ℕ)
local notation "slotRef"=>actualOldCenteredFineSlotEquiv432 N T.common.spinStep.L T.common.cutF
local notation "Regions"=>actualIntrinsicReferencePotentialRegionWordsJan02
  (ActualIntrinsicRegionSignPathJan02 T) (ActualIntrinsicRegionGraphPathJan02 T prior)
  (fun i j=>actualIntrinsicReferenceSignKeepJan02 T R d (slotRef i).1 (slotRef j).1)
  (fun i j=>actualIntrinsicReferenceGraphKeepJan02 T prior R d (slotRef i).1 (slotRef j).1)
  ad bare tail
local notation "Leaf"=>ActualIntrinsicStaticNativeLeafJan02 (Mark:=Mark) T prior W0 D SLog cut Kall Tall
  R d ad bare tail
local notation "Code"=>Finset RawSeed⊕(K⊕(Option Ticket⊕(Exp×ℕ)))
local notation "Basis"=>Finset (SignedSlot FS)
local notation "Payload"=>ActualExplicitLocalGuardTraceJan02 (Site N.val) (Link N.val)×
  Option (Bool×Option ℕ)×Option ℕ×(Finset (NativeSite M.val)×Finset (Link N.val))
local notation "Region"=>ActualIntrinsicRegionWordJan02 (S:=RawSeed)
  (ActualIntrinsicRegionSignPathJan02 T) (ActualIntrinsicRegionGraphPathJan02 T prior)
local notation "AbsLabel"=>ActualExplicitAbsoluteSlotLabelJan02
  (actualOldResolvedOpen432 N M W0).bank (actualOldResolvedPair432 N M W0).bank

/-- All fields are derived from one literal static leaf in its
actual physical key order. The absolute assignment set is
turned into a lookup list only, never used for source CAR
ordering: original numbered input slots are sorted separately. -/
structure ActualIntrinsicNativeLeafInputJan02 where
  rows:List (Code×List (Option (Code×Basis×Finset Mark)))
  payloads:List (Code×Payload)
  regionLabels:List Region
  labels:List AbsLabel
  owners:Finset (Finset RawSeed)
  Xout Dout:Finset (NativeSite M.val)
  reads:Finset Read
  raw:Finset (Link N.val)
  heldCurrent heldEmitted:Finset (Link M.val)
  colored:Finset (Link N.val×Fin 3)
  seedQueries:Finset RawSeed

/-- The fixed physical cutoff rank is defined ONCE on the
reference label universe. Fintype.equivFin is not natural
under arbitrary equivalences. A sector reentry therefore
pulls back this actual rank, never computes another rank on
its isomorphic numerical label universe. -/
def actualIntrinsicNativeLeafFixedRankJan02(k:Code):ℕ:=
  actualPhysicalRank (actualPhysicalCutoffRoster cut Kall Tall (Seed:=RawSeed)) k

variable (l:Leaf)
local notation "order"=>actualStaticIntrinsicKeyOrder cut Kall Tall Regions l
def actualIntrinsicNativeLeafInputJan02:
    ActualIntrinsicNativeLeafInputJan02 (Mark:=Mark) T prior W0 D SLog where
  rows:=actualStaticIntrinsicFirstRecords cut Kall Tall Regions l
  payloads:=order.map (fun k=>let p:=l.2.1 k
    (k.val,actualStaticGuardDecode p.2.1,(p.2.2.1.map (fun a=>(a.1,a.2.map Fin.val))),
      p.2.2.2.1.map Fin.val,p.2.2.2.2.2))
  regionLabels:=actualStaticIntrinsicRegionWords cut Kall Tall Regions l
  labels:=(actualStaticIntrinsicAssignment cut Kall Tall Regions l).toList
  owners:=actualStaticIntrinsicOwnerKeys cut Kall Tall Regions l
  Xout:=actualStaticIntrinsicX cut Kall Tall Regions l
  Dout:=actualStaticIntrinsicD cut Kall Tall Regions l
  reads:=actualStaticIntrinsicReads cut Kall Tall Regions l
  raw:=actualStaticIntrinsicRaw cut Kall Tall Regions l
  heldCurrent:=actualStaticIntrinsicHeldCurrent cut Kall Tall Regions l
  heldEmitted:=actualStaticIntrinsicHeldEmitted cut Kall Tall Regions l
  colored:=actualStaticIntrinsicZ cut Kall Tall Regions l
  seedQueries:=actualStaticIntrinsicSeedQueries cut Kall Tall Regions l

/-- Activity canonical sector reconstructs ONLY the literal
owner-union positives on the actual static query list. The
physical chart thereafter retains all actual Bad(V) as
required by the original selected geometric source. No
outside fine/noise positive enters numerical auxiliary law. -/
def actualIntrinsicNativeLeafBitsJan02 :=
  let p:=actualIntrinsicNativeLeafInputJan02 T prior W0 D SLog cut Kall Tall R d ad bare tail l
  actualIntrinsicSeedBitsFromOwnersJan02 p.seedQueries (p.owners.biUnion id)

end
end Step17Source.Occupied.Marked
