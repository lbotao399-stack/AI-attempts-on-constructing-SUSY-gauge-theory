import ActualOldNativeRegisteredDynamicInputCore432
import ActualOldNativeHeldRegisteredWithQRead432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {n m:ℕ}[NeZero n][NeZero m]{C K:Type}
 [Fintype C][Fintype K][DecidableEq C]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
 (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (a:Site m→TagA) (b:Link m→TagB) (hδ:G.δQ≤1)
variable (X : @XuGap.ActualPhysicalRowPriceBinding851.Input (RegisteredFace n) (Link m) C K n m)
variable (Fell:FlatSymbol HistTwo HistTwo) (R:ℕ)
variable (U V:Config n)
local notation "D" => (actualOldNativeHeldRegisteredInput432 G a b hδ X Fell R U).eval
local notation "E" => (actualOldNativeHeldRegisteredInput432 G a b hδ X Fell R V).eval

def actualOldNativeRegisteredDynamicInputRead432(i:InputRow (RegisteredFace n) (Link m)):Finset (Link n):=
  match i with
  | .inl p=>if p.2.1=0 then actualOldRegisteredFaceReads432 p.1
    else actualOldNativeRegisteredFineSecondaryReads432 R p.1
  | .inr b=>actualOldNativeRawFullBondReads432 G b.1

theorem actualOldNativeRegisteredDynamicInputReadEq432(i:InputRow (RegisteredFace n) (Link m))
    (h:∀e∈actualOldNativeRegisteredDynamicInputRead432 G R i,U e=V e):
    eAll D i=eAll E i:=by
  cases i with
  | inl p=>
    have hf:=actualOldNativeRegisteredFineInputWithQReadEq432 X Fell R U V
      (rawPredictor432 G U a b hδ) (rawPredictor432 G V a b hδ) p
      (fun e he=>h e (by simpa [actualOldNativeRegisteredDynamicInputRead432,actualOldNativeRegisteredFineInputRead432] using he))
    simpa only [eAll,Sum.elim_inl,actualOldNativeHeldRegisteredInput432] using hf
  | inr p=>
    have hQ:=actualOldNativeRawFullPredictorLocal432 G U V a b hδ p.1
      (fun e he=>h e (by simpa [actualOldNativeRegisteredDynamicInputRead432] using he))
    have hn:=actualOldNativeRegisteredNoiseInputWithQReadEq432 X Fell R U V
      (rawPredictor432 G U a b hδ) (rawPredictor432 G V a b hδ) p hQ
    simpa only [eAll,Sum.elim_inr,actualOldNativeHeldRegisteredInput432] using hn

def actualOldNativeRegisteredDynamicFineEnergyReads432(p:RegisteredFace n):Finset (Link n):=
  actualOldRegisteredFaceReads432 p∪actualOldSelectorTestReads432 X.t X.rsel p∪
    actualOldNativeRegisteredFineSecondaryReads432 R p

theorem actualOldNativeRegisteredDynamicFineEnergyReadEq432(p:RegisteredFace n)
    (h:∀e∈actualOldNativeRegisteredDynamicFineEnergyReads432 X R p,U e=V e):
    fineEnergy D p=fineEnergy E p:=by
  simpa only [actualOldNativeHeldRegisteredInput432] using
    actualOldNativeRegisteredFineEnergyWithQReadEq432 X Fell R U V
      (rawPredictor432 G U a b hδ) (rawPredictor432 G V a b hδ) p h

theorem actualOldNativeRegisteredDynamicNoiseEnergyReadEq432(e:Link m)
    (h:∀l∈actualOldNativeRawFullBondReads432 G e,U l=V l):
    noiseEnergy D e=noiseEnergy E e:=by
  have hQ:=actualOldNativeRawFullPredictorLocal432 G U V a b hδ e h
  simpa only [actualOldNativeHeldRegisteredInput432] using
    actualOldNativeRegisteredNoiseEnergyWithQReadEq432 X Fell R U V
      (rawPredictor432 G U a b hδ) (rawPredictor432 G V a b hδ) e hQ
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredDynamicInputReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredDynamicFineEnergyReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredDynamicNoiseEnergyReadEq432
