import ActualOldNativeRawSharedPairTotalL1432
import ActualOldNativeRawProtectedFrameL1432
import ActualOldNativeRawSelectedTwoFrameL1432

/-! Actual original (10.4) mean/sample branch: the prescribed
common frame weighted connector L1 gives a bound for the same raw
chosen predictor. Both min and sampled branches, no small-field
assumption and no reselecting an independent minimizer. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualNativeQuaternionChord851 XuGap.ActualPredictorTrueMean851
 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualFrameRowMinimizer851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativeSignedPathStokes948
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



variable (p:ℕ)(eP:I≃ActualStationaryRectPoint432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=T.lift i)
include hLift

theorem actualOldNativeRawSharedNormalizedPairL1432(U:Config N.val)(y:Site M.val)(hp:0<p):
    (Fintype.card I:ℝ)⁻¹*actualOldPairChordTotal432 (rawPair432 G U y) (actualOldUniformReference432 FrameOrder)≤
      (p:ℝ)*(actualOldNativeRawSharedInternalChord432 (step:=step) (hNM:=hNM) p U y):=by
  have hc:Fintype.card I=p^4:=by
    rw [Fintype.card_congr eP]; simp [ActualStationaryRectPoint432]
  have h:=actualOldNativeRawSharedPairTotalL1432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p eP hLift U y
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [hc]
  push_cast
  have hpn:(p:ℝ)≠0:=by exact_mod_cast hp.ne'
  field_simp [hpn] <;> ring

theorem actualOldNativeRawSharedProtectedInternalL1432(U:Config N.val)(a:Site M.val→TagA)(g:Site N.val→SU2)
    (y:Site M.val)(hp:0<p)(hOK:rawSiteOK432 G U y):
    ∃c:SU2,∑i:I,chord (c⁻¹*rawSelectedFrame432 G U a y i*(g ((G).site y i))⁻¹)≤
      64*(p:ℝ)*(actualOldNativeRawSharedInternalChord432 (step:=step) (hNM:=hNM) p (actualOldLocalGaugeField432 g U) y):=by
  obtain ⟨c,hc⟩:=actualOldNativeRawProtectedFrameL1432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a g y hOK
  refine ⟨c,hc.trans ?_⟩
  have h:=actualOldNativeRawSharedNormalizedPairL1432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p eP hLift (actualOldLocalGaugeField432 g U) y hp
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)

theorem actualOldNativeRawSharedFallbackInternalL1432(U:Config N.val)(a:Site M.val→TagA)(g:Site N.val→SU2)
    (y:Site M.val)(hp:0<p)(hSite:Function.Injective ((G).site y))(hFail:¬rawSiteOK432 G U y)(hElig:rawSiteEligible432 G U y (a y)):
    ∃c:SU2,∑i:I,chord (c⁻¹*rawSelectedFrame432 G U a y i*(g ((G).site y i))⁻¹)≤
      (p:ℝ)*(Cn*(∑f:ActualOldRawPatchFace432 T.lift,chord (plaquetteGroup U ((G).face y f).1 ((G).face y f).2.1 ((G).face y f).2.2))+
      (actualOldNativeRawSharedInternalChord432 (step:=step) (hNM:=hNM) p (actualOldLocalGaugeField432 g U) y)):=by
  let H:=actualOldNativeSelectedFramePatchExtension432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a y
  obtain ⟨c,hc⟩:=actualOldNativeRawSelectedTwoFrameL1432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a y g hSite
  have hH:=actualOldNativeRawSharedNormalizedPairL1432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p eP hLift (actualOldLocalGaugeField432 H U) y hp
  have hg:=actualOldNativeRawSharedNormalizedPairL1432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p eP hLift (actualOldLocalGaugeField432 g U) y hp
  have hE:=actualOldNativeRawFallbackEligibleEdgeL1432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U a y hSite hFail hElig
  change (∑e:ActualOldRawPatchEdge432 T.lift,chord (actualOldLocalGaugeField432 H U ((G).site y ((G).edgeStart y e),(G).edgeAxis y e)))≤_ at hE
  rw [←actualOldNativeRawSharedInternalChordEq432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p eP hLift (actualOldLocalGaugeField432 H U) y] at hE
  refine ⟨c,hc.trans ?_⟩
  rw [mul_add,mul_add]
  exact add_le_add (hH.trans (mul_le_mul_of_nonneg_left hE (by positivity))) hg
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSharedProtectedInternalL1432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSharedFallbackInternalL1432
