import Step05ActualNativeCoarseResidualOrbit432
import Step05ActualNativeJointFineNoiseRegression432

/-! Genuine appended outgoing bare action on the actual coarse
strike projection: same original chart, same old-history appended
F/E signed scalar, normalized second and third read. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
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


open scoped NNReal ENNReal Matrix.Norms.L2Operator

theorem rawTopNativeCoarseBareActionSmooth432
    (J':ℕ)(steps:List ActualOrdinaryHistoryStep)(hA':ActualHistUniformAdmission432 J' (steps++[step]))(hJ':1≤J')
    (κmin:ℝ)(hmin:0<κmin)(hκ':∀s∈steps++[step],κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow':ActualOldHistUniformRowChoice432 J' κmin (rawTopOriginalOutputRow432 row))
    (cutC:RawTopOrdinaryCoordinate432 M):
    ContDiffAt ℝ 3 (rawTopNativeCoarseBareAction432 (N:=N) (M:=M) (step:=step) steps row cutC) 0:=by
  let L:=rawTopNativeJointCoarseExtractCLM432 (N:=N) (M:=M)
  have hf:=rawTopNativeSignedFineMultivarSmooth432 M J' (steps++[step]) hA' hJ' κmin hmin hκ'
    (rawTopOriginalOutputRow432 row) hRow' cutC 0
  have hf':ContDiffAt ℝ 3 (fun u:RawTopPhysicalPotential432 M.val=>rawTopNativeSignedFineGroupScalar432 M
      (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 (rawTopPhysicalRealFrame432 u 1)) (L 0):=by simpa using hf
  exact hf'.comp 0 L.contDiff.contDiffAt

theorem rawTopNativeCoarseBareActionRadial432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cutC:RawTopOrdinaryCoordinate432 M)
    (p:X)(s:ℝ):
    rawTopNativeCoarseBareAction432 (N:=N) (M:=M) (step:=step) steps row cutC (s•p)=
      rawTopOriginalPhysicalSignedFineScalar432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0
        (fun e c=>p.2.2 (e,c)) s:=by
  unfold rawTopNativeCoarseBareAction432
  have hF:rawTopPhysicalRealFrame432 (rawTopNativeJointCoarseExtractCLM432 (s•p)) 1=
      rawTopPhysicalRealFrame432 (fun e c=>p.2.2 (e,c)) s:=by
    funext e
    unfold rawTopPhysicalRealFrame432
    congr 1
    funext c
    simp [rawTopNativeJointCoarseExtractCLM432,rawTopNativeJointCoarseExtractLM432,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  rw [hF,rawTopNativeSignedFineGroupRealRead432]

theorem rawTopNativeCoarseBareActionQuadraticCubic432
    (J':ℕ)(steps:List ActualOrdinaryHistoryStep)(hA':ActualHistUniformAdmission432 J' (steps++[step]))(hJ':1≤J')
    (κmin:ℝ)(hmin:0<κmin)(hκ':∀s∈steps++[step],κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow':ActualOldHistUniformRowChoice432 J' κmin (rawTopOriginalOutputRow432 row))
    (cutC:RawTopOrdinaryCoordinate432 M)(p:X):
    let F:=rawTopNativeCoarseBareAction432 (N:=N) (M:=M) (step:=step) steps row cutC
    let B:RawTopPhysicalPotential432 M.val:=fun e c=>p.2.2 (e,c)
    iteratedFDeriv ℝ 2 F 0 (fun _=>p)/(2:ℝ)=rawTopOrdinaryFineP2_432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 B∧
    iteratedFDeriv ℝ 3 F 0 (fun _=>p)/(6:ℝ)=rawTopOrdinaryFineP3_432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 B:=by
  intro F B
  let U:=actualOldHistUniformContourWidth432 J' κmin (rawTopOriginalOutputRow432 row)
  have hU:0<U:=(actualOldDiagonalHistoryUniformContourAnalyticSafe432 J' (steps++[step]) hA' hJ' κmin hmin hκ'
    (rawTopOriginalOutputRow432 row) hRow' 0).1
  let B0:ℝ:=1+∑e:Link M.val,‖rawTopPhysicalStoredMatrix432 B e‖
  have hB0:0<B0:=by
    have h:0≤∑e:Link M.val,‖rawTopPhysicalStoredMatrix432 B e‖:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
    unfold B0
    linarith
  have hBound(e:Link M.val):‖rawTopPhysicalStoredMatrix432 B e‖≤B0:=by
    have h:=Finset.single_le_sum (f:=fun i:Link M.val=>‖rawTopPhysicalStoredMatrix432 B i‖) (fun i _=>norm_nonneg _) (Finset.mem_univ e)
    unfold B0
    linarith
  let rr:NNReal:=Real.toNNReal (U/(8*B0))
  have hrval:(rr:ℝ)=U/(8*B0):=Real.coe_toNNReal _ (by positivity)
  have hr:0<rr:=by exact_mod_cast (show (0:ℝ)<(rr:ℝ) by rw [hrval];positivity)
  have hu:2*(rr:ℝ)*B0≤U/4:=by rw [hrval];field_simp; nlinarith
  have hF:=rawTopNativeCoarseBareActionSmooth432 (N:=N) (M:=M) J' steps hA' hJ' κmin hmin hκ' row hRow' cutC
  have hLine:(fun s:ℝ=>F (s•p))=rawTopOriginalPhysicalSignedFineScalar432 M (steps++[step])
      (rawTopOriginalOutputRow432 row) cutC 0 B:=funext (rawTopNativeCoarseBareActionRadial432 (N:=N) (M:=M) (step:=step) steps row cutC p)
  constructor
  · rw [←rawTopNativeFiniteOrderIteratedFDerivLineAtZero432 F p 2 (hF.of_le (by norm_num)),hLine]
    simpa using rawTopNativeRadialSignedFineQuadratic432 M J' (steps++[step]) hA' hJ' κmin hmin hκ'
      (rawTopOriginalOutputRow432 row) hRow' B B0 rr hB0.le hr hBound hu cutC 0
  · rw [←rawTopNativeFiniteOrderIteratedFDerivLineAtZero432 F p 3 hF,hLine]
    simpa only [show (Nat.factorial 3:ℕ)=6 by decide, Nat.cast_ofNat] using rawTopOriginalPhysicalSignedFineScalarP3_432 M J' (steps++[step]) hA' hJ' κmin hmin hκ'
      (rawTopOriginalOutputRow432 row) hRow' B B0 rr hB0.le hr hBound hu cutC 0
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCoarseBareActionSmooth432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCoarseBareActionQuadraticCubic432
