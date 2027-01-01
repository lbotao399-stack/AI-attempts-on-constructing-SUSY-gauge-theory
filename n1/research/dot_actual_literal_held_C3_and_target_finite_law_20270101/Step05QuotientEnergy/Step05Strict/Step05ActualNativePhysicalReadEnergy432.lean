import Step05ActualNativeKernelCurl432
import Step05ActualNativeClosedCochain432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter
set_option maxHeartbeats 600000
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
variable (U:Config N.val)(y:Site M.val)
local notation "r" => fineCenter step.L step.hL hNM y
local notation "σ" => T.order y
local notation "Wt" => actualOrderedFrameTable r T.lift σ
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ


theorem rawTopNativeCurlPositiveEnergy432(p:Y)(x:Site N.val)(c:Fin 3)(i j:Fin 4):
    (XuGap.ActualNativeAdditiveAxialCurl851.curl (fun e=>rawTopOriginalJointFine432 N M p e c) x i j)^2≤
      ∑d:HistTwo,(rawTopOrdinaryPhysicalFineTaylorF432 N (rawTopOriginalJointFine432 N M p) (x,d,c) 1)^2:=by
  let a:=fun e=>rawTopOriginalJointFine432 N M p e c
  change (XuGap.ActualNativeAdditiveAxialCurl851.curl a x i j)^2≤_
  have hp (i j:Fin 4)(h:i<j): (XuGap.ActualNativeAdditiveAxialCurl851.curl a x i j)^2≤
      ∑d:HistTwo,(rawTopOrdinaryPhysicalFineTaylorF432 N (rawTopOriginalJointFine432 N M p) (x,d,c) 1)^2:=by
    have he:=Finset.single_le_sum (f:=fun d:HistTwo=>(rawTopOrdinaryPhysicalFineTaylorF432 N (rawTopOriginalJointFine432 N M p) (x,d,c) 1)^2)
      (fun _ _=>sq_nonneg _) (Finset.mem_univ (rawTopNativePositivePair432 i j h))
    rw [rawTopOrdinaryPhysicalFineTaylorF432,rawTopPhysicalFaceCoeffOne432,
      (rawTopNativePositivePairAxes432 i j h).1,(rawTopNativePositivePairAxes432 i j h).2] at he
    exact he
  rcases lt_trichotomy i j with hij|hij|hij
  · exact hp i j hij
  · subst j
    simp [XuGap.ActualNativeAdditiveAxialCurl851.curl]
    positivity
  · have hh:=hp j i hij
    have he:XuGap.ActualNativeAdditiveAxialCurl851.curl a x i j=
        -XuGap.ActualNativeAdditiveAxialCurl851.curl a x j i:=by
      unfold XuGap.ActualNativeAdditiveAxialCurl851.curl
      ring
    rw [he,neg_sq]
    exact hh

theorem rawTopNativeCurlAllEnergy432(p:Y)(x:Site N.val)(c:Fin 3):
    ∑i:Fin 4,∑j:Fin 4,(XuGap.ActualNativeAdditiveAxialCurl851.curl (fun e=>rawTopOriginalJointFine432 N M p e c) x i j)^2≤
      16*∑d:HistTwo,(rawTopOrdinaryPhysicalFineTaylorF432 N (rawTopOriginalJointFine432 N M p) (x,d,c) 1)^2:=by
  calc
    _≤∑i:Fin 4,∑j:Fin 4,∑d:HistTwo,(rawTopOrdinaryPhysicalFineTaylorF432 N (rawTopOriginalJointFine432 N M p) (x,d,c) 1)^2:=
      Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>rawTopNativeCurlPositiveEnergy432 p x c i j))
    _=_:=by simp;ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCurlAllEnergy432
