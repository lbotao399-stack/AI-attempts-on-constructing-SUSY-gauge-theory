import ActualOldNativeHeldRegisteredInputWithQCore432
import ActualOldNativeRawFullBondLikelihoodReadLocal432
/-! The dynamic original registered input is literally the WithQ
constructor evaluated at the original all-branch raw predictor.
No duplicated record elaboration; same actual Q and raw field. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n m:ℕ}[NeZero n][NeZero m]{C K:Type}
 [Fintype C][Fintype K][DecidableEq C]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
 (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (a:Site m→TagA)(b:Link m→TagB)(hδ:G.δQ≤1)

def actualOldNativeHeldRegisteredInput432
    (X:@XuGap.ActualPhysicalRowPriceBinding851.Input (RegisteredFace n) (Link m) C K n m)
    (Fell:FlatSymbol HistTwo HistTwo)(R:ℕ)(U:Config n):
    @XuGap.ActualPhysicalRowPriceBinding851.Input (RegisteredFace n) (Link m) C K n m:=
  actualOldNativeHeldRegisteredInputWithQ432 X Fell R U (rawPredictor432 G U a b hδ)

theorem actualOldNativeRegisteredHeldFixedRows432
    (X:@XuGap.ActualPhysicalRowPriceBinding851.Input (RegisteredFace n) (Link m) C K n m)
    (Fell:FlatSymbol HistTwo HistTwo)(R:ℕ)(U V:Config n):
    ActualOldNativeHeldFixedSixRows432
      (actualOldNativeHeldRegisteredInput432 G a b hδ X Fell R U).eval
      (actualOldNativeHeldRegisteredInput432 G a b hδ X Fell R V).eval:=
  actualOldNativeRegisteredFixedRowsWithQ432 X Fell R U V
    (rawPredictor432 G U a b hδ) (rawPredictor432 G V a b hδ)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldRegisteredInput432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredHeldFixedRows432
