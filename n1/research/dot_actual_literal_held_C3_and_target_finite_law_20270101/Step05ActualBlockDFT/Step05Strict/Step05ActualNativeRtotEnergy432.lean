import Step05ActualNativeGaugeRtotUniform432
import Step05ActualNativeSampleMeanEnergy432
import Step05ActualNativeRtotGaugeCurve432
import Step05ActualNativeHarmonicMeanZero432
import Step05ActualNativeHarmonicMeanZero432
import ActualOldNativeCenteredForestCoordinateCore432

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


theorem rawTopNativeRtotUniformEnergy432(q:RawTopOriginalGaugeSite432 N→ℝ)
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d):
    ∑k,(rawTopOriginalRtot432 N M G*ᵥq) k^2≤17*∑x:RawTopOriginalGaugeSite432 N,(q x)^2:=by
  classical
  rw [Fintype.sum_sum_type]
  have hf:∀e:Link N.val×Fin 3,(rawTopOriginalRtot432 N M G*ᵥq) (.inl e)=
    q (e.1.1,e.2)-q (advance e.1.1 e.1.2,e.2):=rawTopNativeRtotFineAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q
  have hc:∀e:Site M.val×Fin 3,(rawTopOriginalRtot432 N M G*ᵥq) (.inr e)=
    -rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q e.1 e.2:=by
    intro e;exact rawTopNativeRtotFrameAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q e.1 e.2
  simp_rw [hf,hc,neg_sq]
  have hb:∑e:Site M.val×Fin 3,(rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q e.1 e.2)^2≤
      ∑x:RawTopOriginalGaugeSite432 N,(q x)^2:=by
    rw [Fintype.sum_prod_type]
    exact rawTopNativeGaugeAverageUniformEnergy432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q hMember
  have ha:∑e:Link N.val×Fin 3,(q (e.1.1,e.2)-q (advance e.1.1 e.1.2,e.2))^2≤16*∑x:RawTopOriginalGaugeSite432 N,(q x)^2:=by
    let e:=fun j:Fin 4=>Equiv.prodCongr (rawTopNativeAdvanceEquiv432 (m:=N.val) j) (Equiv.refl (Fin 3))
    have hh:=rawTopNativeGaugeShiftEnergy432 e q
    have he:(∑p:Link N.val×Fin 3,(q (p.1.1,p.2)-q (advance p.1.1 p.1.2,p.2))^2)=
      ∑j:Fin 4,∑x:RawTopOriginalGaugeSite432 N,(q x-q (e j x))^2:=by
      let f:(Link N.val×Fin 3)≃(Fin 4×RawTopOriginalGaugeSite432 N) := {
        toFun := fun x=>(x.1.2,(x.1.1,x.2))
        invFun := fun y=>((y.2.1,y.1),y.2.2)
        left_inv x:=by rcases x with ⟨⟨x,j⟩,c⟩;rfl
        right_inv y:=by rcases y with ⟨j,⟨x,c⟩⟩;rfl }
      calc
        _=∑u:Fin 4×RawTopOriginalGaugeSite432 N,(q u.2-q (e u.1 u.2))^2:=Fintype.sum_equiv f _ _ (fun _=>rfl)
        _=_:=Fintype.sum_prod_type _
    rw [he]
    norm_num at hh
    exact hh
  linarith only [ha,hb]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRtotUniformEnergy432
