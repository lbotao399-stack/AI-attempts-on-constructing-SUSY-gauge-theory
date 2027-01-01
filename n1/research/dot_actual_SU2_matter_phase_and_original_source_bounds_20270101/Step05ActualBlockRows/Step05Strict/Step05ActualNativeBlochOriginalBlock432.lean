import Step05ActualNativeBlochOriginalBlockCore432
import ActualOldNativeRecordStraightRebind432
import Step05ActualNativeJointP2FullPhysical432
import Step05ActualNativeHarmonicMeanZero432

/-! Original joint physical tangent reindexed by the actual
centered physical cell and coarse frame coordinate, per color.
The block operator is exactly the physical curl and true ordered
centered noise line, including the actual center seam. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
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
local notation "L"=>step.L
local notation "C"=>(((step.L-1)/2:ℕ):ℤ)
local notation "D"=>Fin step.J→(Fin 4→Fin step.L)
local notation "Y"=>RawTopOriginalJointTangent432 N M→ℝ
local notation "F"=>rawTopNativeBlochCellField432 L step.hL hNM
local notation "E"=>actualOldNativeSiteEquiv432 M
local notation "cell"=>actualOldUncutPhysicalCellEquiv432 L step.hL hNM
local notation "root"=>fineCenter step.L step.hL hNM

theorem rawTopNativeBlockLinePhysical432(p:Y)(c:Fin 3)(y:Site M.val)(z:LiftVector)(j:Fin 4):
    rawTopNativeBlockLine432 L step.hL (rawTopNativeBlockOfJoint432 (hNM:=hNM) p c)
      (fun i=>z i+C) j (E y)=
      (sumSigned (fun l=>p (.inl (l,c))) (endSigned (root y) (canonicalRoute z)) (List.replicate L (.inl j)):ℂ):=by
  have he(k:Fin L):(rawTopBlochShift432 (fun i=>z i+C) j k.val)=
      (fun i=>rawTopBlochShift432 z j k.val i+C):=by funext i; unfold rawTopBlochShift432;ring
  unfold rawTopNativeBlockLine432
  simp_rw [he,rawTopNativeBlockFinePhysical432 (hNM:=hNM) p c y,←rawTopNativeBlochRootReplicate432 L step.hL hNM]
  rw [actualOldNativeReplicatePositiveSum432]
  push_cast
  rfl

theorem rawTopNativeBlockNoisePhysical432(p:Y)(c:Fin 3)(y:Site M.val)(j:Fin 4):
    rawTopNativeBlockRead432 L step.hL (rawTopNativeBlockActualOffset432 T)
      (rawTopNativeBlockOfJoint432 (hNM:=hNM) p c) (E y) (.inr j)=
      (p (.inr (y,c))-p (.inr (advance y j,c))+
      rawTopNativeActualLineAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p (y,j) c:ℂ):=by
  unfold rawTopNativeBlockRead432
  simp only [rawTopNativeBlockOfJoint432,Equiv.symm_apply_apply]
  rw [←rawTopNativeBlochPhysicalAdvance432 y j,Equiv.symm_apply_apply]
  have hl(d:D):rawTopNativeBlockLine432 L step.hL (rawTopNativeBlockOfJoint432 (hNM:=hNM) p c) (rawTopNativeBlockActualOffset432 T d) j (E y)=
      (sumSigned (fun l=>p (.inl (l,c))) ((G).site y (T.member d)) (List.replicate L (.inl j)):ℂ):=
    rawTopNativeBlockLinePhysical432 (hNM:=hNM) p c y (T.lift (T.member d)) j
  simp_rw [hl]
  unfold rawTopNativeActualLineAverage432
  push_cast
  rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeBlockNoisePhysical432
