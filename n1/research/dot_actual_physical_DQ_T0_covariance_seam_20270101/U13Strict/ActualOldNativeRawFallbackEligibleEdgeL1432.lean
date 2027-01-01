import ActualOldNativeRawSelectedTwoFrameL1432
import ActualOldNativeCenteredForestCoordinateCore432

/-! Actual original (10.4) mean/sample branch: the prescribed
common frame weighted connector L1 gives a bound for the same raw
chosen predictor. Both min and sampled branches, no small-field
assumption and no reselecting an independent minimizer. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualNativeQuaternionChord851 XuGap.ActualPredictorTrueMean851
 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualFrameRowMinimizer851 XuGap.ActualReplicaPlaquette851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn




theorem actualOldNativeRawSharedEdgeEndpoint432(y:Site M.val)(e:ActualOldRawPatchEdge432 T.lift):
    advance ((G).site y ((G).edgeStart y e)) ((G).edgeAxis y e)=(G).site y ((G).edgeEnd y e):=by
  apply siteCoordInjective
  intro j
  change actualOldNativeCoord432 _ j=actualOldNativeCoord432 _ j
  rw [actualOldNativeCoordAdvance432]
  change actualOldNativeCoord432 (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift e.val.1))) j+
    (if e.val.2.2=j then 1 else 0)=actualOldNativeCoord432
      (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift e.val.2.1))) j
  simp only [actualOldNativeCoordEndSigned432,canonicalRoute_net]
  rw [e.property]
  by_cases h:e.val.2.2=j
  · subst j
    simp [actualOldRawPatchUnit432,Pi.add_apply,Int.cast_add,add_assoc]
  · simp [h,Ne.symm h,actualOldRawPatchUnit432,Pi.add_apply,Int.cast_add]

/-- Actual fallback selected frame extension has exactly the physical
eligible tagged edge L1 bound on the true lifted raw patch. -/
theorem actualOldNativeRawFallbackEligibleEdgeL1432
    (U:Config N.val)(a:Site M.val→TagA)(y:Site M.val)
    (hSite:Function.Injective ((G).site y))
    (hFail:¬rawSiteOK432 G U y)(hElig:rawSiteEligible432 G U y (a y)):
    let H:=actualOldNativeSelectedFramePatchExtension432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a y
    (∑e:ActualOldRawPatchEdge432 T.lift,
      chord (actualOldLocalGaugeField432 H U ((G).site y ((G).edgeStart y e),(G).edgeAxis y e)))≤
      Cn*∑p:ActualOldRawPatchFace432 T.lift,
        chord (plaquetteGroup U ((G).face y p).1 ((G).face y p).2.1 ((G).face y p).2.2):=by
  classical
  intro H
  have he (e:ActualOldRawPatchEdge432 T.lift):
      chord (actualOldLocalGaugeField432 H U ((G).site y ((G).edgeStart y e),(G).edgeAxis y e))=
      chord (rawAxial432 G U y (a y) ((G).edgeStart y e)*
        U ((G).site y ((G).edgeStart y e),(G).edgeAxis y e)*
        (rawAxial432 G U y (a y) ((G).edgeEnd y e))⁻¹):=by
    have hRead (i:I):H ((G).site y i)=rawSelectedFrame432 G U a y i:=
      actualOldNativeSelectedFramePatchRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a y hSite i
    unfold actualOldLocalGaugeField432
    rw [actualOldNativeRawSharedEdgeEndpoint432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y e,
      hRead,hRead]
    simp only [rawSelectedFrame432,if_neg hFail]
  simp_rw [he]
  exact hElig

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawFallbackEligibleEdgeL1432
