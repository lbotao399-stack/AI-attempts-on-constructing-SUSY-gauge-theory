import Step05ActualNativeCrossPeriodChosenRootAndCenter432
import ActualOldRawPushWeightMean432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped BigOperators
variable {n m n' m':ℕ}[NeZero n][NeZero m][NeZero n'][NeZero m']
variable {Patch Order TagA TagB Box Edge Face Edge' Face':Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face][Fintype Edge'][Fintype Face']
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (H:RawPredictorGeometry (n:=n') (m:=m') (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge') (Face:=Face') JN)
theorem rawTopNativeCrossPeriodDecodedPredictor432(U:Config n)(V:Config n')
    (a:Site m→TagA)(a':Site m'→TagA)(b:Link m→TagB)(b':Link m'→TagB)
    (e:Link m)(e':Link m')(hδ:G.δQ≤1)(hδ':H.δQ≤1)
    (hδEq:G.δQ=H.δQ)(hOK:rawBondOK432 G U a e)
    (hRead:∀d:Fin JN→Box,rawConnector432 G U a e (G.decode e d)=rawConnector432 H V a' e' (H.decode e' d)):
    rawBondAverage432 G U a e=rawBondAverage432 H V a' e'∧rawBondOK432 H V a' e'∧
      rawPredictor432 G U a b hδ e=rawPredictor432 H V a' b' hδ' e':=by
  have hAvg:rawBondAverage432 G U a e=rawBondAverage432 H V a' e':=by
    unfold rawBondAverage432 rawBondWeight432
    rw [actualOldRawPushWeightMean432,actualOldRawPushWeightMean432]
    simp_rw [hRead]
  have hOk':rawBondOK432 H V a' e':=by
    unfold rawBondOK432 at hOK ⊢
    rw [←hAvg,←hδEq]
    exact hOK
  refine ⟨hAvg,hOk',?_⟩
  unfold rawPredictor432 rawSelectedBond432
  rw [dif_pos hOK,dif_pos hOk']
  congr 1
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodDecodedPredictor432
