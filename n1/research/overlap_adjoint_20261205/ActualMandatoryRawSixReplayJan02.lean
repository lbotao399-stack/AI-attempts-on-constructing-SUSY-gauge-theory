import B7ActualOldRegisteredStructuralPacketCurrentRebind432
import ActualOldRegisteredSixEnergyReadAgreement432
import ActualOldNativeSignedStoredField432
import ActualOldReverseRawPredictorCompleteRead432

/-! The original mandatory raw six-energy coefficient, not an
analytic min-Q optional term. Actual same fixed held V/copy, literal
moving physical raw U and true rawPredictor, same signed stored
read packet already used by the current actual master. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
variable {N M : ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
variable {I:Type} [DecidableEq I]
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=N.val)(m:=M.val)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:G.δQ≤1)
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
  (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(R:ℕ)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (U U' Ubar:Config N.val)(V:Config M.val)
variable (h:ActualFirstSignedChannel432)
local notation "US" => actualOldOrdinarySignedNativeField432 N cutF U h
local notation "US'" => actualOldOrdinarySignedNativeField432 N cutF U' h
local notation "UB" => actualOldOrdinarySignedNativeField432 N cutF Ubar h
local notation "VS" => actualOldOrdinarySignedNativeField432 M cutC V h
local notation "QS" => actualOldOrdinarySignedNativeField432 M cutC (rawPredictor432 G U a b hδ) h
local notation "QS'" => actualOldOrdinarySignedNativeField432 M cutC (rawPredictor432 G U' a b hδ) h
local notation "X" => registeredOrdinaryInput S step row v US UB VS QS R
local notation "X'" => registeredOrdinaryInput S step row v US' UB VS QS' R

theorem actualMandatoryRawValueKeyReentryJan02(D:Rows F B C K)(p:RawRow F B C K):
    rawValue D p=actualOldSixEnergyNumericalRead432 D (actualOldRawRowEnergyKey432 p):=by
  rcases p with p|b|p|p|k|p <;> rfl

theorem actualMandatoryRawSixReplayJan02(p:RawRow F B C K)
    (hread:∀e∈(actualOldCurrentRawEnergyStructuralPacket432 (I:=I)
      step cutF cutC G R v.t v.tc v.rsel h false p).raw,U e=U' e):
    rawValue X.eval p=rawValue X'.eval p:=by
  classical
  let P:=actualOldSixEnergyStructuralRead432 step R v.t v.tc v.rsel (actualOldRawRowEnergyKey432 p)
  have hA:ActualOldPacketAgreement432 US US' UB UB VS VS QS QS' P:=by
    refine ⟨?_,fun _ _=>rfl,fun _ _=>rfl,?_⟩
    · intro e he
      have he0:actualOldOrdinarySignedNativeStored432 cutF h e∈
          (actualOldCurrentRawEnergyStructuralPacket432 (I:=I)
            step cutF cutC G R v.t v.tc v.rsel h false p).raw:=by
        unfold actualOldCurrentRawEnergyStructuralPacket432 actualOldStructuralPacketToCurrent432
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
      rw [actualOldNativeSignedStoredValue432,actualOldNativeSignedStoredValue432,hread _ he0]
    · intro e he
      let q:=actualOldOrdinarySignedNativeStored432 cutC h e
      have hQ:∀l∈rawBondCompleteReads432 G q,U l=U' l:=by
        intro l hl
        apply hread l
        unfold actualOldCurrentRawEnergyStructuralPacket432 actualOldStructuralPacketToCurrent432
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_image.mpr ⟨e,he,rfl⟩,hl⟩
      have hp:rawPredictor432 G U a b hδ q=rawPredictor432 G U' a b hδ q:=
        (rawBondAndLikelihoodReadEq432 G U U' a b hδ q hQ).1
      rw [actualOldNativeSignedStoredValue432,actualOldNativeSignedStoredValue432,hp]
  rw [actualMandatoryRawValueKeyReentryJan02,actualMandatoryRawValueKeyReentryJan02]
  exact actualOldSixEnergyStructuralReadEq432 US US' UB UB VS VS QS QS' S step row v R
    (actualOldRawRowEnergyKey432 p) hA

end
end Step17Source.Occupied.Marked
