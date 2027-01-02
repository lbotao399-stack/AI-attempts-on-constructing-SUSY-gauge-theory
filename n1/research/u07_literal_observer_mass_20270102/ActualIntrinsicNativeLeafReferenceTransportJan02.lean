import ActualIntrinsicStaticNativeLeafInputJan02
import ActualIntrinsicAbsoluteLabelTransportJan02

/-! Transport one stage's immutable reference leaf input into the
actual canonical physical sector. Path atoms are transported at
their ORIGINAL native endpoints, not by comparing coefficients.
The reference key order is retained; the sector compiler must
verify the physical stage rank is the same. No extra choices
or numerical value callback. Source candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.IntrinsicStageJan02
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
variable (prior:ExplicitGraphState N)
variable (Wr Wa:ActualOldResolvedWick432 N M Read)
variable (Dr Da Sr Sa:PathMatrix NS NS)
local notation "Er"=>ActualStageExponentKey Dr Sr E
local notation "Ea"=>ActualStageExponentKey Da Sa E
local notation "Kr"=>Finset RawSeed⊕(K⊕(Option Ticket⊕(Er×ℕ)))
local notation "Ka"=>Finset RawSeed⊕(K⊕(Option Ticket⊕(Ea×ℕ)))
local notation "Or"=>(actualOldResolvedOpen432 N M Wr).bank
local notation "Oa"=>(actualOldResolvedOpen432 N M Wa).bank
local notation "Cr"=>(actualOldResolvedPair432 N M Wr).bank
local notation "Ca"=>(actualOldResolvedPair432 N M Wa).bank
variable (graphIso:∀i j,Dr.Path i j≃Da.Path i j)
variable (scalarIso:∀i j,Sr.Path i j≃Sa.Path i j)
variable (openIso:∀i o,Or.Path i o≃Oa.Path i o)
variable (pairIso:∀i j,Cr.Path i j≃Ca.Path i j)

/-- Old E unchanged; D keeps both endpoints, intrinsic
SLog keeps the exact diagonal endpoint. The scalar path
iso is the genuine original base/regional raw-owner syntax
iso (NOT a permutation of actual primary region ranks). -/
def actualIntrinsicNativeReferenceExponentIsoJan02:Er≃Ea where
  toFun
    | .inl e=>.inl e
    | .inr (.inl ⟨i,j,p⟩)=>.inr (.inl ⟨i,j,graphIso i j p⟩)
    | .inr (.inr ⟨i,p⟩)=>.inr (.inr ⟨i,scalarIso i i p⟩)
  invFun
    | .inl e=>.inl e
    | .inr (.inl ⟨i,j,p⟩)=>.inr (.inl ⟨i,j,(graphIso i j).symm p⟩)
    | .inr (.inr ⟨i,p⟩)=>.inr (.inr ⟨i,(scalarIso i i).symm p⟩)
  left_inv:=by rintro (e|⟨⟨i,j,p⟩|⟨i,p⟩⟩) <;> simp
  right_inv:=by rintro (e|⟨⟨i,j,p⟩|⟨i,p⟩⟩) <;> simp

def actualIntrinsicNativeReferenceKeyIsoJan02:Kr≃Ka:=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr
      (actualIntrinsicNativeReferenceExponentIsoJan02 (E:=E) Dr Da Sr Sa graphIso scalarIso)
      (Equiv.refl _))))

local notation "keyIso"=>actualIntrinsicNativeReferenceKeyIsoJan02 (E:=E)(K:=K)(Ticket:=Ticket)
    Dr Da Sr Sa graphIso scalarIso
local notation "absIso"=>actualIntrinsicAbsoluteLabelTransportJan02 Or Oa Cr Ca openIso pairIso
local notation "InputR"=>ActualIntrinsicNativeLeafInputJan02 (Mark:=Mark) T prior Wr Dr Sr
local notation "InputA"=>ActualIntrinsicNativeLeafInputJan02 (Mark:=Mark) T prior Wa Da Sa

/-- All metadata come from the same actual immutable
reference leaf. No re-sort in the sector-dependent bank:
the original fixed physical key order and first slot
ordinals are retained by the map. All registry fields
and owner/seed bits are literally unchanged. -/
def actualIntrinsicNativeLeafReferenceInputJan02(p:InputR):InputA where
  rows:=p.rows.map (fun r=>(keyIso r.1,r.2.map
    (fun q=>q.map (fun u=>(keyIso u.1,u.2)))))
  payloads:=p.payloads.map (fun q=>(keyIso q.1,q.2))
  regionLabels:=p.regionLabels
  labels:=p.labels.map absIso
  owners:=p.owners
  Xout:=p.Xout
  Dout:=p.Dout
  reads:=p.reads
  raw:=p.raw
  heldCurrent:=p.heldCurrent
  heldEmitted:=p.heldEmitted
  colored:=p.colored
  seedQueries:=p.seedQueries

local notation "rebind"=>actualIntrinsicNativeLeafReferenceInputJan02 T prior Wr Wa Dr Da Sr Sa
  graphIso scalarIso openIso pairIso

theorem actualIntrinsicNativeLeafReferenceSeedExactJan02(p:InputR):
    actualIntrinsicSeedBitsFromOwnersJan02 (rebind p).seedQueries ((rebind p).owners.biUnion id)=
      actualIntrinsicSeedBitsFromOwnersJan02 p.seedQueries (p.owners.biUnion id):=rfl

theorem actualIntrinsicNativeLeafReferenceRowsExactJan02(p:InputR):
    ((rebind p).rows.map Prod.fst).map keyIso.symm=p.rows.map Prod.fst:=by
  simp [actualIntrinsicNativeLeafReferenceInputJan02,List.map_map,Function.comp_def]

theorem actualIntrinsicNativeLeafReferenceLabelsExactJan02(p:InputR):
    (rebind p).labels.map absIso.symm=p.labels:=by
  simp [actualIntrinsicNativeLeafReferenceInputJan02,List.map_map,Function.comp_def]

theorem actualIntrinsicNativeLeafReferencePayloadKeysExactJan02(p:InputR):
    ((rebind p).payloads.map Prod.fst).map keyIso.symm=p.payloads.map Prod.fst:=by
  simp [actualIntrinsicNativeLeafReferenceInputJan02,List.map_map,Function.comp_def]

/-- The original stage rank must be transported exactly,
not reconstructed on a differently ordered arbitrary
equivalent Fintype. For a literal unchanged actual path
syntax/keep the path isos and the key map are refl. -/
def ActualIntrinsicNativeReferenceRankReceiptJan02
    (rankR:Kr→ℕ)(rankA:Ka→ℕ):Prop:=
  ∀k,rankA (keyIso k)=rankR k

end
end Step17Source.Occupied.Marked
