import ActualOldRegisteredStructuralZero432

/-! Exact actual original field-role read agreement on the finite
physical packet, before physical signed reindex and selected graph
expansion. Raw predictor equality is its actual tagged key
dependency, not arbitrary numerical value. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "F" => RegisteredFace n
local notation "B" => RegisteredBond m
local notation "C" => RegisteredFace m
local notation "K" => RegisteredComplement m
variable (U U' Ubar Ubar':Config n)(V V':Config m)(Q Q':B→SU2)

structure ActualOldPacketAgreement432(P:ActualOldRawEnergyReadPacket432 n m):Prop where
  raw:∀e∈P.raw,U e=U' e
  copied:∀e∈P.copied,Ubar e=Ubar' e
  coarse:∀e∈P.coarse,V e=V' e
  predictor:∀e∈P.predictor,Q e=Q' e

local notation "Agr" => ActualOldPacketAgreement432 U U' Ubar Ubar' V V' Q Q'

theorem actualOldPacketAgreeUnionLeft432(P P':ActualOldRawEnergyReadPacket432 n m)
    (h:Agr (actualOldReadUnion432 P P')):Agr P:=by
  exact ⟨fun e he=>h.raw e (by simp [actualOldReadUnion432,he]),
    fun e he=>h.copied e (by simp [actualOldReadUnion432,he]),
    fun e he=>h.coarse e (by simp [actualOldReadUnion432,he]),
    fun e he=>h.predictor e (by simp [actualOldReadUnion432,he])⟩

theorem actualOldPacketAgreeUnionRight432(P P':ActualOldRawEnergyReadPacket432 n m)
    (h:Agr (actualOldReadUnion432 P P')):Agr P':=by
  exact ⟨fun e he=>h.raw e (by simp [actualOldReadUnion432,he]),
    fun e he=>h.copied e (by simp [actualOldReadUnion432,he]),
    fun e he=>h.coarse e (by simp [actualOldReadUnion432,he]),
    fun e he=>h.predictor e (by simp [actualOldReadUnion432,he])⟩

theorem actualOldPacketAgreeBiUnion432{I:Type}(s:Finset I)
    (P:I→ActualOldRawEnergyReadPacket432 n m)(h:Agr (actualOldReadBiUnion432 s P))
    (i:I)(hi:i∈s):Agr (P i):=by
  exact ⟨fun e he=>h.raw e (Finset.mem_biUnion.mpr ⟨i,hi,he⟩),
    fun e he=>h.copied e (Finset.mem_biUnion.mpr ⟨i,hi,he⟩),
    fun e he=>h.coarse e (Finset.mem_biUnion.mpr ⟨i,hi,he⟩),
    fun e he=>h.predictor e (Finset.mem_biUnion.mpr ⟨i,hi,he⟩)⟩

variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
  (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(R:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar V Q R
local notation "X'" => registeredOrdinaryInput S step row v U' Ubar' V' Q' R

theorem actualOldRegisteredMReadEq432(a:InputRow F B)(q:CC C)
    (h:Agr (actualOldMRead432 step R a q)):X.M a q=X'.M a q:=by
  cases a with
  | inl p=>exact actualOldMixedEntryReadEq432 S step row Ubar Ubar' R p.1.1 q.1.1
      _ _ p.2.2 q.2.2 h.copied
  | inr b=>exact actualOldSameLevelEntryReadEq432 _ V V' (R/step.L) b.1.1 q.1.1
      _ _ b.2 q.2.2 h.coarse

theorem actualOldRegisteredNReadEq432(k:K)(q:CC C)
    (h:Agr (actualOldNRead432 step R k q)):X.N k q=X'.N k q:=by
  exact actualOldSameLevelEntryReadEq432 _ V V' (R/step.L) k.1 q.1.1
    _ _ k.2.2 q.2.2 h.coarse

theorem actualOldRegisteredNoiseReadEq432(b:B)
    (h:Agr (actualOldNoisePacket432 b)):X.noiseGroup b=X'.noiseGroup b:=by
  have hV:=h.coarse b (by simp [actualOldNoisePacket432])
  have hQ:=h.predictor b (by simp [actualOldNoisePacket432])
  exact congrArg₂ (fun u q:SU2=>u*q⁻¹) hV hQ

theorem actualOldRegisteredRawFaceReadEq432(p:F)
    (h:Agr (actualOldRawFacePacket432 p)):X.fineGroup p=X'.fineGroup p:=
  actualOldRegisteredFaceReadEq432 U U' p h.raw

theorem actualOldRegisteredCoarseFaceReadEq432(p:C)
    (h:Agr (actualOldCoarseFacePacket432 p)):X.coarseGroup p=X'.coarseGroup p:=
  actualOldRegisteredFaceReadEq432 V V' p h.coarse

end
end Step17Source.Occupied.Marked
