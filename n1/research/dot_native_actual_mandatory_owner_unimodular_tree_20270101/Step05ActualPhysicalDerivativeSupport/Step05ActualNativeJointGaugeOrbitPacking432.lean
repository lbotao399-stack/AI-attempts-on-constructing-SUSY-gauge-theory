import Step05ActualNativeJointGaugeOrbitCurve432
import Step05ActualNativeRtotGaugeCurve432

/-! Exact packing of original joint tangent and coarse source
into the actual multivariate chart, and exact identification of
the true nonlinear gauge orbit's first derivative with v+Rtot q.
Acceleration is a physical tangent when its separate coarse
source projection vanishes. -/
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

local notation "X" => RawTopActualJointAllInput432 N M


def rawTopNativePackJoint432(v:Y)(B:RawTopPhysicalPotential432 M.val):X:=
  rawTopNativeJointStrike432 (N:=N) (M:=M) (rawTopOriginalJointFine432 N M v) (rawTopOriginalJointFrame432 N M v) B

def rawTopNativeUnpackJoint432(p:X):Y:=
  Sum.elim p.1 p.2.1

def rawTopNativeUnpackCoarse432(p:X):RawTopPhysicalPotential432 M.val:=
  fun e c=>p.2.2 (e,c)

theorem rawTopNativePackUnpackJoint432(p:X):
    rawTopNativePackJoint432 (N:=N) (M:=M) (rawTopNativeUnpackJoint432 p) (rawTopNativeUnpackCoarse432 p)=p:=by
  cases p with
  | mk fine rest=>
    cases rest
    rfl

theorem rawTopNativePackJointAdd432(v w:Y)(B:RawTopPhysicalPotential432 M.val):
    rawTopNativePackJoint432 (N:=N) (M:=M) (v+w) B=
      rawTopNativePackJoint432 (N:=N) (M:=M) v B+rawTopNativePackJoint432 (N:=N) (M:=M) w 0:=by
  unfold rawTopNativePackJoint432 rawTopNativeJointStrike432 rawTopOriginalJointFine432 rawTopOriginalJointFrame432
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · funext p
      change B p.1 p.2=B p.1 p.2+0
      ring

theorem rawTopNativeCoarseProjectionUnpack432(p:X)
    (h:rawTopNativeJointCoarseProjection432 (N:=N) (M:=M) p=0):rawTopNativeUnpackCoarse432 p=0:=by
  funext e c
  exact congrFun h (e,c)

theorem rawTopNativeJointGaugeOrbitTangentPack432(v:Y)(B:RawTopPhysicalPotential432 M.val)(q:RawTopOriginalGaugeSite432 N→ℝ):
    rawTopNativeJointGaugeOrbitTangent432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      (fun p=>v (.inl p)) (rawTopOriginalJointFrame432 N M v) (fun p=>B p.1 p.2) q=
      rawTopNativePackJoint432 (N:=N) (M:=M) (v+rawTopOriginalRtot432 N M G*ᵥq) B:=by
  unfold rawTopNativeJointGaugeOrbitTangent432 rawTopNativePackJoint432 rawTopNativeJointStrike432
    rawTopOriginalJointFine432 rawTopOriginalJointFrame432
  apply Prod.ext
  · funext p
    change v (.inl p)+q (p.1.1,p.2)-q (advance p.1.1 p.1.2,p.2)=
      (v+rawTopOriginalRtot432 N M G*ᵥq) (.inl p)
    rw [Pi.add_apply,rawTopNativeRtotFineAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
    ring
  · apply Prod.ext
    · funext p
      change v (.inr p)-rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q p.1 p.2=
        (v+rawTopOriginalRtot432 N M G*ᵥq) (.inr p)
      rw [Pi.add_apply,rawTopNativeRtotFrameAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
      ring
    · rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointGaugeOrbitTangentPack432
