import ActualOldFrameGlobalMinL1_432
import ActualOldReverseRawPredictorSharedLiftGeometry432
import OriginalActualRepairedGaugeFrame851

/-! Actual old raw protected selected site frame on the SAME
raw and original ordered patch. Global minimum stays global
under a true sitewise gauge change, with each transformed
endpoint frame multiplied by g(site)^−1. Actual all24 reversed
path roster and identity self paths paid exactly. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualReplicaParent851
open scoped BigOperators
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=It) step hNM cutF V)
local notation "Lift" => (T.sites actualFirstIdentityChannel432).lift
local notation "Box" => (Fin 4→Fin step.L)
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→It×FrameOrder)
variable (member:Link M.val→TagB→It)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn

def actualOldRawReverseOrderEquiv432:FrameOrder≃FrameOrder where
  toFun:=actualReverseOrder
  invFun:=actualReverseOrder
  left_inv:=by intro p;ext i;fin_cases i<;>simp [actualReverseOrder]
  right_inv:=by intro p;ext i;fin_cases i<;>simp [actualReverseOrder]

theorem actualOldRawSharedPairEnds432(y:Site M.val)(i j:It)(o:FrameOrder):
    endSigned (G.site y i) (G.pairPath y i j o)=G.site y j:=by
  exact actualOrderedRelativeEndpoint (fineCenter step.L step.hL hNM y) o (Lift i) (Lift j)

theorem actualOldRawSharedPairGauge432(U:Config N.val)(g:Site N.val→SU2)
    (y:Site M.val)(i j:It)(o:FrameOrder):
    rawPair432 G (gaugeFrame g U) y i j o=
      g (G.site y i)*rawPair432 G U y i j o*(g (G.site y j))⁻¹:=by
  unfold rawPair432
  rw [gaugeFrameRoute,actualOldRawSharedPairEnds432 T axialDecode member decode δF δQ Cn]

theorem actualOldRawSharedPairReverse432(U:Config N.val)(y:Site M.val)(i j:It)(o:FrameOrder):
    rawPair432 G U y j i (actualOldRawReverseOrderEquiv432 o)=
      (rawPair432 G U y i j o)⁻¹:=by
  unfold rawPair432
  rw [←actualOldRawSharedPairEnds432 T axialDecode member decode δF δQ Cn y i j o]
  have hh:G.pairPath y j i (actualOldRawReverseOrderEquiv432 o)=
      reverseGaugeRoute (G.pairPath y i j o):=by
    change actualOrderedLiftRoute (actualReverseOrder o) (Lift i-Lift j)=
      reverseGaugeRoute (actualOrderedLiftRoute o (Lift j-Lift i))
    rw [actualOrderedRouteReverse]
    congr 1
    abel
  rw [hh,actualGaugeReverseTransport]

theorem actualOldRawSharedPairSelf432(U:Config N.val)(y:Site M.val)(i:It)(o:FrameOrder):
    rawPair432 G U y i i o=1:=by
  unfold rawPair432 actualOldRawSharedLiftPredictorGeometry432
  simp [actualOrderedRouteSelf]

/-- Actual protected selected raw frame, compared to common
axial gauge g. This is still the same global rooted minimum
as in the used raw predictor; the transformed endpoints
are only coordinates for the proof. No new fitting. -/
theorem actualOldRawSharedProtectedFrameL1_432
    (U:Config N.val)(g:Site N.val→SU2)(a:Site M.val→TagA)(y:Site M.val)
    (hOK:rawSiteOK432 G U y):
    ∃c:SU2,∑i:It,chord (c⁻¹*rawSelectedFrame432 G U a y i*(g (G.site y i))⁻¹)≤
      64*((Fintype.card It:ℝ)⁻¹*
        actualOldPairChordTotal432 (rawPair432 G (gaugeFrame g U) y)
          (actualOldUniformReference432 FrameOrder)):=by
  let h:=fun i=>rawSelectedFrame432 G U a y i*(g (G.site y i))⁻¹
  let W:=rawPair432 G (gaugeFrame g U) y
  let w:=actualOldUniformReference432 FrameOrder
  have hmin:∀k,totalCost W w h≤totalCost W w k:=by
    intro k
    let kout:=fun i=>k i*g (G.site y i)
    have he:∀i j o,h i*W i j o*(h j)⁻¹=
        rawSelectedFrame432 G U a y i*rawPair432 G U y i j o*
          (rawSelectedFrame432 G U a y j)⁻¹:=by
      intro i j o
      dsimp [h,W]
      rw [actualOldRawSharedPairGauge432 T axialDecode member decode δF δQ Cn]
      group
    have hk:∀i j o,k i*W i j o*(k j)⁻¹=
        kout i*rawPair432 G U y i j o*(kout j)⁻¹:=by
      intro i j o
      dsimp [W,kout]
      rw [actualOldRawSharedPairGauge432 T axialDecode member decode δF δQ Cn]
      group
    unfold totalCost pairCost
    simp_rw [he,hk]
    simp only [rawSelectedFrame432,hOK,if_true]
    exact rawRootedMinCost432 G U y kout
  obtain ⟨c,hc⟩:=actualOldGlobalFrameL1_432 W w (actualOldUniformReferenceNonneg432 FrameOrder)
    (actualOldUniformReferenceUnit432 FrameOrder) actualOldRawReverseOrderEquiv432
    (actualOldRawSharedPairReverse432 T axialDecode member decode δF δQ Cn (gaugeFrame g U) y)
    (fun _=>rfl) (actualOldRawSharedPairSelf432 T axialDecode member decode δF δQ Cn (gaugeFrame g U) y)
    h hmin
  refine ⟨c,?_⟩
  simpa [h,W,w,mul_assoc] using hc

end Step17Source.Occupied.Marked
