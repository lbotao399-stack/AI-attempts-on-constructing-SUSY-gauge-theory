import ActualOldNativeStationaryTreeChart432
import Step05ActualNativeGaugeOrbitFineLog432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualGeneratedSeedGeometry851
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance p535NZ : NeZero N.val:=⟨N.ne_zero⟩
local instance p535MZ : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance p535NE : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn

open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ
local notation "V" => actualOldPhysicalInsertedField432 (fun (_:Link N.val)=>(1:SU2))
open Filter
open scoped Topology ContDiff
abbrev ActualOldNativeStationaryActive432(tag:Site M.val→FrameOrder):Type := {p:Link N.val×Fin 3 // actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag p.1=false}
def actualOldNativeStationaryFill432(tag:Site M.val→FrameOrder)(z:ActualOldNativeStationaryActive432 (step:=step) (hNM:=hNM) tag→ℝ):ActualFrameInput N.val := fun p=>if h:actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag p.1=false then z ⟨p,h⟩ else 0
def actualOldNativeStationarySection432(tag:Site M.val→FrameOrder)(ψ:Site M.val→ActualFrameInput N.val→Fin 3→ℝ)(z:ActualOldNativeStationaryActive432 (step:=step) (hNM:=hNM) tag→ℝ):Y:=Sum.elim (actualOldNativeStationaryFill432 tag z) (fun p=> -ψ p.1 (actualOldNativeStationaryFill432 tag z) p.2)
def actualOldNativeStationaryTreeLog432(rad:ℝ)(tag:Site M.val→FrameOrder)(v:Y)(p:ActualOldNativeStationaryActive432 (step:=step) (hNM:=hNM) tag):ℝ:= actualOldCompactLogVector432 (actualOldNativeStationaryJointTreeField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad tag v p.1.1) p.1.2

theorem actualOldNativeStationaryFillContinuous432(tag:Site M.val→FrameOrder): Continuous (actualOldNativeStationaryFill432 (step:=step) (hNM:=hNM) tag) :=by
  apply continuous_pi;intro p
  by_cases hp:actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag p.1=false
  · simpa [actualOldNativeStationaryFill432,hp] using (continuous_apply (⟨p,hp⟩:ActualOldNativeStationaryActive432 (step:=step) (hNM:=hNM) tag) : Continuous (fun z:ActualOldNativeStationaryActive432 (step:=step) (hNM:=hNM) tag→ℝ=>z ⟨p,hp⟩))
  · simpa [actualOldNativeStationaryFill432,hp] using (continuous_const : Continuous (fun _:ActualOldNativeStationaryActive432 (step:=step) (hNM:=hNM) tag→ℝ=> (0:ℝ)))

theorem actualOldNativeStationaryTreeSectionRight432(rad:ℝ)(tag:Site M.val→FrameOrder)(ψ:Site M.val→ActualFrameInput N.val→Fin 3→ℝ)(he:∀ᶠ u in 𝓝 (0:ActualFrameInput N.val),∀y,rawTopOriginalCenter432 G rad (V u) y=actualFrameExpGroup (ψ y u)):
 (fun z:ActualOldNativeStationaryActive432 (step:=step) (hNM:=hNM) tag→ℝ=>fun p=>actualOldNativeStationaryTreeLog432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad tag (actualOldNativeStationarySection432 tag ψ z) p)=ᶠ[𝓝 0] id:=by
  let Act:=ActualOldNativeStationaryActive432 (step:=step) (hNM:=hNM) tag
  let F:=actualOldNativeStationaryFill432 (step:=step) (hNM:=hNM) tag
  let S:=actualOldNativeStationarySection432 (step:=step) (hNM:=hNM) tag ψ
  have hF0:F (0:Act→ℝ)=0:=by
    funext p
    by_cases hp:actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag p.1=false <;> simp [F,actualOldNativeStationaryFill432,hp]
  have hFc:Continuous F:=actualOldNativeStationaryFillContinuous432 tag
  have hct:ContinuousAt F (0:Act→ℝ):=hFc.continuousAt
  have hFT:Tendsto F (𝓝 (0:Act→ℝ)) (𝓝 (0:ActualFrameInput N.val)):=by simpa only [hF0] using hct.tendsto
  have hLog:∀ᶠ z in 𝓝 (0:Act→ℝ),∀e:Link N.val,actualOldCompactLogVector432 (actualFrameExpGroup (fun c=>F z (e,c)))=(fun c=>F z (e,c)):=by
    apply eventually_all.2;intro e
    have hc:Continuous (fun z:Act→ℝ=>fun c:Fin 3=>F z (e,c)):=continuous_pi (fun c=>(continuous_apply (e,c)).comp hFc)
    have hz:(fun c:Fin 3=>F (0:Act→ℝ) (e,c))=0:=by rw [hF0];rfl
    have hct2:ContinuousAt (fun z:Act→ℝ=>fun c:Fin 3=>F z (e,c)) (0:Act→ℝ):=hc.continuousAt
    have ht:Tendsto (fun z:Act→ℝ=>fun c:Fin 3=>F z (e,c)) (𝓝 0) (𝓝 0):=by simpa only [hz] using hct2.tendsto
    simpa only [id_eq] using ht.eventually actualOldCompactLogExpLocal432
  filter_upwards [hFT.eventually he,hLog] with z hcen hlog
  have hFR:actualOldNativeStationaryJointRoot432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad (S z)=(fun _=>1):=by
    funext y
    unfold actualOldNativeStationaryJointRoot432 actualOldNativeStationaryJointFrame432 actualOldNativeStationaryJointFine432
    change actualFrameExpGroup (fun c=> -ψ y (F z) c)*rawTopOriginalCenter432 G rad (V (F z)) y=1
    rw [hcen y,actualOldFrameExpGroupNegInv432]
    group
  have hU(e:Link N.val)(he:actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag e=true):V (F z) e=1:=by
    have hz:(fun c:Fin 3=>F z (e,c))=0:=by funext c;simp [F,actualOldNativeStationaryFill432,he]
    unfold actualOldPhysicalInsertedField432
    rw [hz,actualOldFrameExpZero432,mul_one]
  have hX:actualOldNativeStationaryJointTreeField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad tag (S z)=V (F z):=by
    unfold actualOldNativeStationaryJointTreeField432 actualOldNativeStationaryJointTreeGauge432
    change actualOldLocalGaugeField432 (actualOldNativeStationaryTreeFrame432 (step:=step) (hNM:=hNM) tag (V (F z)) (actualOldNativeStationaryJointRoot432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad (S z))) (V (F z))=V (F z)
    rw [hFR]
    exact actualOldNativeStationaryTreeFrameSection432 tag (V (F z)) hU
  funext p
  change actualOldNativeStationaryTreeLog432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad tag (S z) p=z p
  unfold actualOldNativeStationaryTreeLog432
  rw [hX]
  unfold actualOldPhysicalInsertedField432
  simp only [mul_one]
  rw [hlog p.1.1]
  simp [F,actualOldNativeStationaryFill432,p.2]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryFillContinuous432
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryTreeSectionRight432
