import ActualOldNativeSameTagFlatGramColorScalar432
import ActualOldNativeColorWindowScalarPullback432
import ActualOldNativeSameTagEmptyFlatGram432
import ActualOldNativeGroupedColorLinearCancel432
/-! The actual original same-tag flat selected A.L is scalar in
color on each physical row, including the full contour ell*DF
channel, all H signed rows and actual color-blind selector. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualSelectedGramWindowBinding851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "H"=>ActualOldNativeAffineChannel432
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "R" => actualOldNativeAllChannelRawL432 (hNM:=hNM) T (1:Config M.val) axialDecode member decode
  δF δQ Cn a b hδQ steps row v (1:Config M.val) cut

variable (tag:Site M.val→FrameOrder)(r:ℝ)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A"=>actualOldNativeSameTagEmptyFlatRows432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen

local notation "W"=>actualOldOrdinaryNativeWindows432 N M step.L (actualOldNativeEmptySeedSites432 (M:=M)) r
  (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)
local notation "Gflat"=>actualOldNativeSameTagEmptyFlatGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen
theorem actualOldNativeSameTagFlatGramScalarLift432:
    Gflat=actualOldNativeScalarColorLift432 (fun x y=>Gflat (x,0) (y,0)):=by
  funext x y
  rcases x with ⟨q,c⟩
  rcases y with ⟨q',d⟩
  rw [actualOldNativeFlatGramColorScalar432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen]
  unfold actualOldNativeScalarColorLift432
  by_cases h:c=d <;> simp [h]
theorem actualOldNativeSameTagFlatWindowScalar432(e:Link N.val)(c:Fin 3)(u:ℝ):
    let P:=actualOldNativeDetWindowPatch432 step.L r (e,c)
    let Q:=actualOldNativeDetPhysicalLinkWindow432 step.L r e
    let E:Q×Fin 3≃P:=(actualOldNativeDetWindowColorEquiv432 step.L r e c).symm
    let C:Matrix (Link N.val) (Link N.val) ℝ:=fun x y=>Gflat (x,0) (y,0)
    let AP:Matrix P P ℝ:=(Gflat+u•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)).submatrix
      (fun i:P=>i.val) (fun i:P=>i.val)
    AP.submatrix E E=actualOldNativeScalarColorLift432
      (C.submatrix (fun i:Q=>i.val) (fun i:Q=>i.val)+u•(1:Matrix Q Q ℝ)):=by
  dsimp only
  -- Rewrite only the full Gflat on left; the scalar color0
  -- entries on right remain the same true actual Gflat.
  let C:Matrix (Link N.val) (Link N.val) ℝ:=fun x y=>Gflat (x,0) (y,0)
  have hEq:Gflat=actualOldNativeScalarColorLift432 C:=
    actualOldNativeSameTagFlatGramScalarLift432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen
  change _=actualOldNativeScalarColorLift432
    (C.submatrix (fun i:actualOldNativeDetPhysicalLinkWindow432 step.L r e=>i.val) (fun i:actualOldNativeDetPhysicalLinkWindow432 step.L r e=>i.val)+u•1)
  conv_lhs=> rw [hEq]
  exact actualOldNativeDetWindowSubmatrixReindex432 step.L r e c C u
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameTagFlatGramScalarLift432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameTagFlatWindowScalar432
