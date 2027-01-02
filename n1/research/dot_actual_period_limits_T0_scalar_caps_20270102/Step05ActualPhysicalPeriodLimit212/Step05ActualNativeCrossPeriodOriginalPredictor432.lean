import Step05ActualNativeCrossPeriodOriginalCenter432
import ActualOldNativeRawPhysicalUniformMean432

/-! Same original raw predictor on two literal periodic geometries
when both endpoint rooted frames and every ordered live straight
sample agree. The actual decoder push weights agree on the same
draw roster. Successful original raw branch is preserved; no
independent normalized model or denominator is introduced. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompactAngle851
open XuGap.ActualPredictorTrueMean851
open XuGap.ActualNativeSignedPathStokes948
open scoped Matrix BigOperators
variable {n m n' m':ℕ}[NeZero n][NeZero m][NeZero n'][NeZero m']
variable {Patch Order TagA TagB Box Edge Face:Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (H:RawPredictorGeometry (n:=n') (m:=m') (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

theorem rawTopNativeCrossPeriodOriginalConnector432(U:Config n)(V:Config n')
    (a:Site m→TagA)(b:Site m'→TagA)(e:Link m)(e':Link m')
    (hGL:rawSiteOK432 G U e.1)(hGR:rawSiteOK432 G U (advance e.1 e.2))
    (hHL:rawSiteOK432 H V e'.1)(hHR:rawSiteOK432 H V (advance e'.1 e'.2))
    (hLeft:∀d:TagB,rawRootedMin432 G U e.1 (G.sampleLeft e d)=rawRootedMin432 H V e'.1 (H.sampleLeft e' d))
    (hRight:∀d:TagB,rawRootedMin432 G U (advance e.1 e.2) (G.sampleRight e d)=
      rawRootedMin432 H V (advance e'.1 e'.2) (H.sampleRight e' d))
    (hLine:∀d:TagB,signedTransport U (G.site e.1 (G.sampleLeft e d)) (List.replicate G.L (.inl e.2))=
      signedTransport V (H.site e'.1 (H.sampleLeft e' d)) (List.replicate H.L (.inl e'.2))):
    ∀d:TagB,rawConnector432 G U a e d=rawConnector432 H V b e' d:=by
  intro d
  simp [rawConnector432,rawSelectedFrame432,hGL,hGR,hHL,hHR,hLeft,hRight,hLine]

theorem rawTopNativeCrossPeriodOriginalRawPredictor432(U:Config n)(V:Config n')
    (a:Site m→TagA)(b:Site m'→TagA)(β:Link m→TagB)(β':Link m'→TagB)
    (e:Link m)(e':Link m')(hδ:G.δQ≤1)(hδ':H.δQ≤1)
    (hδEq:G.δQ=H.δQ)(hOK:rawBondOK432 G U a e)
    (hRead:∀d:TagB,rawConnector432 G U a e d=rawConnector432 H V b e' d)
    (hDecode:G.decode e=H.decode e'):
    rawBondAverage432 G U a e=rawBondAverage432 H V b e'∧rawBondOK432 H V b e'∧
      rawPredictor432 G U a β hδ e=rawPredictor432 H V b β' hδ' e':=by
  have hC:rawConnector432 G U a e=rawConnector432 H V b e':=funext hRead
  have hW:rawBondWeight432 G e=rawBondWeight432 H e':=by
    unfold rawBondWeight432
    rw [hDecode]
  have hAvg:rawBondAverage432 G U a e=rawBondAverage432 H V b e':=by
    unfold rawBondAverage432
    rw [hC,hW]
  have hOk':rawBondOK432 H V b e':=by
    unfold rawBondOK432 at hOK ⊢
    rw [←hAvg,←hδEq]
    exact hOK
  refine ⟨hAvg,hOk',?_⟩
  unfold rawPredictor432 rawSelectedBond432
  rw [dif_pos hOK,dif_pos hOk']
  congr 1
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodOriginalConnector432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodOriginalRawPredictor432
