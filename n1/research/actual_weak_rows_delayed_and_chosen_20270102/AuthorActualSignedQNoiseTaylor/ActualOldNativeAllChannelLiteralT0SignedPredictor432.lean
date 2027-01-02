import ActualOldNativeAffineSignedT0UniformPredictor432
import ActualOldNativeAllChannelLiteralT0RawLaw432
import ActualOldNativeAffineSignedT0PredictorSuccess432
import ActualOldNativeRawUniformThresholdSpec432
import ActualOldNativeRawSiteOKUniformUnique432
/-! Original before-L unique rooted frame and literal successful old Q
supply the full spatial signed Q on the same literal T0. No tag covariance
is assumed on failed masks. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativeSignedPathStokes948
noncomputable section
set_option maxHeartbeats 1500000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "AA" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "BB" => ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty BB:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:Site M.val→FrameOrder)(δF δQ Cn:ℝ)
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order 0 δF δQ Cn
local notation "T" => actualOldNativeLiteralT0432 step.L step.J hNM order 0
variable (h:ActualOldNativeAffineChannel432)
local notation "E" => actualOldNativeAffineSignedT0Label432 step.L step.J h

/-- Actual literal all-H physical T0 registration, not an
arbitrary T table. The original raw law is fixed across channels,
and signed spatial field covariance is the successful original
predictor theorem, with actual negative stored predecessor.
Tag choices may differ on the same successful unique branch. -/
theorem actualOldNativeAllChannelLiteralT0SignedPredictor432
    (U:Config N.val)
    (a a':Site M.val→AA)(b b':Link M.val→BB)(hδQ:δQ≤1)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (y:Site M.val)(i:Fin 4)(hOdd:step.L%2=1)
    (hSite:∀z∈({y,advance y i}:Finset (Site M.val)),
      rawSiteOK432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM)
        (actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order
          actualOldNativeAffineIdentityChannel432)
        (fun (_:Site M.val) (a:AA)=>a) (fun (_:Link M.val) (b:BB)=>b.val)
        (fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn)
        U (actualOldNativeAffineSignedSite432 h z))
    (hOK:rawBondOK432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM)
        (actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order
          actualOldNativeAffineIdentityChannel432)
        (fun (_:Site M.val) (a:AA)=>a) (fun (_:Link M.val) (b:BB)=>b.val)
        (fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn)
        U a (actualOldNativeAffineSignedStored432 h (y,i))):
    let G0:=actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM)
        (actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order
          actualOldNativeAffineIdentityChannel432)
        (fun (_:Site M.val) (a:AA)=>a) (fun (_:Link M.val) (b:BB)=>b.val)
        (fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn
    let Gh:=actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM)
        (actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order h)
        (fun (_:Site M.val) (a:AA)=>a) (fun (_:Link M.val) (b:BB)=>b.val)
        (fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn
    rawPredictor432 Gh (actualOldNativeAffineSignedField432 U h) a' b' hδQ (y,i)=
      actualOldNativeAffineSignedField432 (rawPredictor432 G0 U a b hδQ) h (y,i):=by
  intro G0 Gh
  have hG0:G0=G:=actualOldNativeAllChannelLiteralT0RawLaw432 (hNM:=hNM) order actualOldNativeAffineIdentityChannel432 δF δQ Cn
  have hGh:Gh=G:=actualOldNativeAllChannelLiteralT0RawLaw432 (hNM:=hNM) order h δF δQ Cn
  have hS:∀z∈({y,advance y i}:Finset (Site M.val)),rawSiteOK432 G U (actualOldNativeAffineSignedSite432 h z):=by
    intro z hz
    rw [←hG0]
    exact hSite z hz
  have hB:rawBondOK432 G U a (actualOldNativeAffineSignedStored432 h (y,i)):=by
    rw [←hG0]
    exact hOK
  have hPred (A B : RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=I) (Order:=FrameOrder)
      (TagA:=AA) (TagB:=BB) (Box:=Fin 4→Fin step.L)
      (Edge:=ActualOldRawPatchEdge432 (T).lift) (Face:=ActualOldRawPatchFace432 (T).lift) step.J)
      (he:A=B) (hA:A.δQ≤1) (hB:B.δQ≤1) (W:Config N.val) (aa:Site M.val→AA) (bb:Link M.val→BB) :
      rawPredictor432 A W aa bb hA = rawPredictor432 B W aa bb hB := by
    subst B
    rfl
  have hq0:=hPred G0 G hG0 hδQ hδQ U a b
  have hqh:=hPred Gh G hGh hδQ hδQ (actualOldNativeAffineSignedField432 U h) a' b'
  calc
    _ = rawPredictor432 G (actualOldNativeAffineSignedField432 U h) a' b' hδQ (y,i) := congrFun hqh (y,i)
    _ = actualOldNativeAffineSignedField432 (rawPredictor432 G U a b hδQ) h (y,i) :=
      actualOldNativeAffineSignedT0UniformPredictor432 (hNM:=hNM) order δF δQ Cn h
        U a a' b b' hδQ hδF hF y i hOdd hS hB
    _ = _ := congrArg (fun F:Config M.val=>actualOldNativeAffineSignedField432 F h (y,i)) hq0.symm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelLiteralT0SignedPredictor432
