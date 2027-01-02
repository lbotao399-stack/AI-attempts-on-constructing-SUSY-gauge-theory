import ActualOldNativeHeldRegisteredWithQRead432
import ActualOldNativeSignedPhysicalFieldRead432
import ActualOldNativeRawFullBondLikelihoodReadLocal432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualPhysicalFlatSymbolEntry851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {n m:ℕ}[NeZero n][NeZero m]{C K:Type}
 [Fintype C][Fintype K][DecidableEq C]
local notation "F" => RegisteredFace n
local notation "B" => Link m
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
 (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (a:Site m→TagA) (b:Link m→TagB) (hδ:G.δQ≤1)
variable (h:ActualOldNativeSignedPhysicalChannel432)
variable (X : @XuGap.ActualPhysicalRowPriceBinding851.Input (RegisteredFace n) (Link m) C K n m)
variable (Fell:FlatSymbol HistTwo HistTwo) (R:ℕ)
variable (U V:Config n)
local notation "Us" => actualOldNativeSignedPhysicalField432 h U
local notation "Vs" => actualOldNativeSignedPhysicalField432 h V
local notation "Q" => actualOldNativeSignedPhysicalField432 h (rawPredictor432 G U a b hδ)
local notation "Q'" => actualOldNativeSignedPhysicalField432 h (rawPredictor432 G V a b hδ)
local notation "D" => (actualOldNativeHeldRegisteredInputWithQ432 X Fell R Us Q).eval
local notation "E" => (actualOldNativeHeldRegisteredInputWithQ432 X Fell R Vs Q').eval
def actualOldNativeSignedRawPredictorRead432(e:B):Finset (Link n):=
  actualOldNativeRawFullBondReads432 G (actualOldNativeSignedPhysicalStored432 h e)
theorem actualOldNativeSignedRawPredictorReadEq432(e:B)
    (hr:∀l∈actualOldNativeSignedRawPredictorRead432 G h e,U l=V l):
    (Q) e=(Q') e:=by
  apply actualOldNativeSignedPhysicalFieldReadEq432
  exact actualOldNativeRawFullPredictorLocal432 G U V a b hδ _ hr
def actualOldNativeSignedRegisteredFineEnergyReads432(p:F):Finset (Link n):=
  (actualOldNativeRegisteredFineEnergyRead432 X R p).image (actualOldNativeSignedPhysicalStored432 h)
theorem actualOldNativeSignedRegisteredFineEnergyReadEq432(p:F)
    (hr:∀l∈actualOldNativeSignedRegisteredFineEnergyReads432 h X R p,U l=V l):
    fineEnergy D p=fineEnergy E p:=by
  apply actualOldNativeRegisteredFineEnergyWithQReadEq432
  exact actualOldNativeSignedPhysicalFullReadEq432 h U V _ hr

theorem actualOldNativeSignedRegisteredNoiseEnergyReadEq432(e:B)
    (hr:∀l∈actualOldNativeSignedRawPredictorRead432 G h e,U l=V l):
    noiseEnergy D e=noiseEnergy E e:=by
  apply actualOldNativeRegisteredNoiseEnergyWithQReadEq432
  exact actualOldNativeSignedRawPredictorReadEq432 G a b hδ h U V e hr
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedRawPredictorReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedRegisteredFineEnergyReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedRegisteredNoiseEnergyReadEq432
