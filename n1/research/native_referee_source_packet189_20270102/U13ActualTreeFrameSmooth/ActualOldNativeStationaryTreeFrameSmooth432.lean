import ActualOldNativeStationaryTreeFrame432
import Step05ActualNativeRawJointNoiseFlatSmooth432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualGeneratedSeedGeometry851
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance p533NZ : NeZero N.val:=⟨N.ne_zero⟩
local instance p533MZ : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance p533NE : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn

open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
theorem actualOldNativeStationarySignedTransportSmooth432 {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X] {n:ℕ}[NeZero n] (x0:X)(U:X→Config n)(hU:∀e i j,ContDiffAt ℝ ⊤ (fun t=>fundamental (U t e) i j) x0)(x:Site n)(p:List Step)(i j:Fin 2):
 ContDiffAt ℝ ⊤ (fun t=>fundamental (signedTransport (U t) x p) i j) x0:=by
 induction p generalizing x i j with
 | nil=> simpa [signedTransport,fund_one] using (contDiffAt_const : ContDiffAt ℝ ⊤ (fun _:X=>(1:Mat2) i j) x0)
 | cons s p ih=>
   change ContDiffAt ℝ ⊤ (fun t=>fundamental (stepUnit (U t) x s * signedTransport (U t) (stepEnd x s) p) i j) x0
   apply rawTopGroupProductEntrySmoothAt432
   · intro a b; cases s with
     | inl μ=>exact hU (x,μ) a b
     | inr μ=>exact rawTopGroupInverseEntrySmoothAt432 x0 (fun t=>U t (retreat x μ,μ)) (hU (retreat x μ,μ)) a b
   · intro a b; exact ih (stepEnd x s) a b

theorem actualOldNativeStationaryTreeFrameSmooth432 {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X] (x0:X)
 (tag:Site M.val→FrameOrder)(U:X→Config N.val)(F:X→Site M.val→SU2)
 (hU:∀e i j,ContDiffAt ℝ ⊤ (fun t=>fundamental (U t e) i j) x0)
 (hF:∀y i j,ContDiffAt ℝ ⊤ (fun t=>fundamental (F t y) i j) x0)
 (x:Site N.val)(i j:Fin 2):
 ContDiffAt ℝ ⊤ (fun t=>fundamental (actualOldNativeStationaryTreeFrame432 (step:=step) (hNM:=hNM) tag (U t) (F t) x) i j) x0:=by
  unfold actualOldNativeStationaryTreeFrame432 actualOldNativeRawLocalTreeGauge432
  exact rawTopGroupProductEntrySmoothAt432 x0 _ _ (hF (physicalParent (m:=M.val) step.L x)) (actualOldNativeStationarySignedTransportSmooth432 x0 U hU _ _) i j
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationarySignedTransportSmooth432
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryTreeFrameSmooth432
