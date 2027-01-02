import ActualOldNativeStationaryTreeChart432
import ActualOldNativeStationaryTreeFrameSmooth432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualGeneratedSeedGeometry851
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance p536NZ : NeZero N.val:=⟨N.ne_zero⟩
local instance p536MZ : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance p536NE : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn

open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ
local notation "V" => actualOldPhysicalInsertedField432 (fun (_:Link N.val)=>(1:SU2))
open scoped ContDiff Topology
open Filter
theorem actualOldNativeStationaryJointTreeFieldSmooth432(rad:ℝ)(tag:Site M.val→FrameOrder)(ψ:Site M.val→ActualFrameInput N.val→Fin 3→ℝ)(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)(he:∀ᶠ u in 𝓝 (0:ActualFrameInput N.val),∀y,rawTopOriginalCenter432 G rad (V u) y=actualFrameExpGroup (ψ y u)):
 let X:=actualOldNativeStationaryJointTreeField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad tag
 X 0=(fun _=>1) ∧ ∀e i j,ContDiffAt ℝ ⊤ (fun v:Y=>fundamental (X v e) i j) 0:=by
  intro X
  let L:Y→ActualFrameInput N.val:=fun v p=>v (.inl p)
  let U:=actualOldNativeStationaryJointFine432 (N:=N) (M:=M)
  let F:=actualOldNativeStationaryJointRoot432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad
  let g:=actualOldNativeStationaryJointTreeGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad tag
  have hL:ContDiffAt ℝ ⊤ L 0:=by apply contDiffAt_pi';intro p;fun_prop
  have hL0:L 0=0:=rfl
  have hLT:Tendsto L (𝓝 0) (𝓝 0):=by simpa only [hL0] using hL.continuousAt.tendsto
  have hU : ∀e i j,ContDiffAt ℝ ⊤ (fun v:Y=>fundamental (U v e) i j) 0:=by
    intro e i j
    unfold U actualOldNativeStationaryJointFine432 actualOldPhysicalInsertedField432
    simp only [mul_one]
    exact rawTopGroupExpEntrySmoothAt432 0 _ (by apply contDiffAt_pi';intro c;fun_prop) i j
  have hF : ∀y i j,ContDiffAt ℝ ⊤ (fun v:Y=>fundamental (F v y) i j) 0:=by
    intro y i j
    unfold F actualOldNativeStationaryJointRoot432
    apply rawTopGroupProductEntrySmoothAt432
    · intro a b
      unfold actualOldNativeStationaryJointFrame432
      exact rawTopGroupExpEntrySmoothAt432 0 _ (by apply contDiffAt_pi';intro c;fun_prop) a b
    · intro a b
      have hcv:ContDiffAt ℝ ⊤ (fun v:Y=>fundamental (actualFrameExpGroup (ψ y (L v))) a b) 0:=rawTopGroupExpEntrySmoothAt432 0 _ ((hψ y).comp 0 hL) a b
      apply hcv.congr_of_eventuallyEq
      filter_upwards [hLT.eventually he] with v hv
      exact congrArg (fun w:SU2=>fundamental w a b) (hv y)
  have hg:∀x i j,ContDiffAt ℝ ⊤ (fun v:Y=>fundamental (g v x) i j) 0:=fun x i j=>actualOldNativeStationaryTreeFrameSmooth432 (step:=step) (hNM:=hNM) (0:Y) tag U F hU hF x i j
  have hU0:U 0=(fun _=>1):=by
    change V (0:ActualFrameInput N.val)=(fun _=>1)
    exact actualOldPhysicalInsertedFieldZero432 (fun _=>1)
  have hF0:F 0=(fun _=>1):=by
    funext y
    unfold F actualOldNativeStationaryJointRoot432 actualOldNativeStationaryJointFrame432
    change actualFrameExpGroup (0:Fin 3→ℝ)*rawTopOriginalCenter432 G rad (V 0) y=1
    rw [he.self_of_nhds y,hψ0]
    simp [actualOldFrameExpZero432]
  constructor
  · unfold X actualOldNativeStationaryJointTreeField432 actualOldNativeStationaryJointTreeGauge432
    change actualOldLocalGaugeField432 (actualOldNativeStationaryTreeFrame432 (step:=step) (hNM:=hNM) tag (U 0) (F 0)) (U 0)=_
    rw [hF0,actualOldNativeStationaryTreeFrameSection432 tag _ (by intro e _; rw [hU0]),hU0]
  · intro e i j
    change ContDiffAt ℝ ⊤ (fun v:Y=>fundamental (g v e.1*U v e*(g v (advance e.1 e.2))⁻¹) i j) 0
    apply rawTopGroupProductEntrySmoothAt432
    · exact fun a b=>rawTopGroupProductEntrySmoothAt432 0 _ _ (hg e.1) (hU e) a b
    · exact fun a b=>rawTopGroupInverseEntrySmoothAt432 0 _ (hg (advance e.1 e.2)) a b
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryJointTreeFieldSmooth432
