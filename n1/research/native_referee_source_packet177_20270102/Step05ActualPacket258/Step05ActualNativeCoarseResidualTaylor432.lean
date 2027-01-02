import Step05ActualNativeCoarseBareActionTaylor432
import Step05ActualNativeJointFineNoiseFirstZero432
import Step05ActualNativeJointGaugeOrbitPacking432
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Genuine original residual scalar regularity and its exact
quadratic/cubic coefficient, with same actual outgoing bare row.
Both first differentials vanish at the actual flat compact field. -/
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


open scoped NNReal ENNReal Matrix.Norms.L2Operator

local notation "cent"=>(fun (_:Fin 4)=>(((step.L-1)/2:ℕ):ZMod N.val))
theorem rawTopNativeCoarseBareActionFirstZero432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cutC:RawTopOrdinaryCoordinate432 M)
    (hcd:0≤(rawTopOriginalOutputRow432 row).cdfine):
    iteratedFDeriv ℝ 1 (rawTopNativeCoarseBareAction432 (N:=N) (M:=M) (step:=step) steps row cutC) 0=0:=by
  let F:=rawTopNativeCoarseBareAction432 (N:=N) (M:=M) (step:=step) steps row cutC
  have hf0:F 0=0:=by
    unfold F rawTopNativeCoarseBareAction432
    rw [map_zero]
    have hU:rawTopPhysicalRealFrame432 (0:RawTopPhysicalPotential432 M.val) 1=(fun _=>1):=by
      funext e
      unfold rawTopPhysicalRealFrame432
      have hz:(fun a:Fin 3=>(1:ℝ)*(0:RawTopPhysicalPotential432 M.val) e a)=(0:Fin 3→ℝ):=by funext a;simp
      rw [hz,actualOldFrameExpZero432]
    rw [hU]
    exact rawTopNativeSignedFineGroupFlatZero432 (N:=M) (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0
  have hmin:IsLocalMin F 0:=by
    apply Filter.Eventually.of_forall
    intro p
    rw [hf0]
    exact rawTopNativeSignedFineGroupNonnegative432 (N:=M) (steps++[step]) (rawTopOriginalOutputRow432 row) hcd cutC 0 _
  have hf:=hmin.fderiv_eq_zero
  ext m
  rw [iteratedFDeriv_one_apply,hf]
  rfl

theorem rawTopNativeJointResidualTaylor432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a))
    (hc:∀y,rawTopOriginalCenter432 G rad U0 y=1)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (J J':ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(cut:RawTopOrdinaryCoordinate432 N)
    (hA':ActualHistUniformAdmission432 J' (steps++[step]))(hJ':1≤J')
    (hκ':∀s∈steps++[step],κmin≤s.κ)(hRow':ActualOldHistUniformRowChoice432 J' κmin (rawTopOriginalOutputRow432 row))
    (cutC:RawTopOrdinaryCoordinate432 M)(hcd:0≤row.cdfine)(hcd':0≤(rawTopOriginalOutputRow432 row).cdfine)(hκs:0≤step.κ):
    let F:=rawTopNativeJointResidualAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut cutC
    ContDiffAt ℝ 3 F 0∧iteratedFDeriv ℝ 1 F 0=0∧
    ∀p:X,
      let w:=rawTopNativeUnpackJoint432 p
      let B:=rawTopNativeUnpackCoarse432 p
      iteratedFDeriv ℝ 2 F 0 (fun _=>p)/(2:ℝ)=
        rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut w B-
        rawTopOrdinaryFineP2_432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 B∧
      iteratedFDeriv ℝ 3 F 0 (fun _=>p)/(6:ℝ)=
        rawTopOrdinaryFineP3_432 N steps row cut cent (rawTopOriginalJointFine432 N M w)+
        rawTopOriginalJointNoiseCoeff432 G step.κ rad a b hδQ (rawTopOriginalJointFine432 N M w)
           (rawTopOriginalJointFrame432 N M w) B 3-
        rawTopOrdinaryFineP3_432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 B:=by
  intro F
  let f:=rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut
  let g:=rawTopNativeCoarseBareAction432 (N:=N) (M:=M) (step:=step) steps row cutC
  have hf:=rawTopNativeJointFineNoiseActionSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    ψ hψ he hδ hsmall hQpos J steps hA hJ κmin hmin hκ row hRow cut
  have hg:=rawTopNativeCoarseBareActionSmooth432 (N:=N) (M:=M) J' steps hA' hJ' κmin hmin hκ' row hRow' cutC
  have hf1:=rawTopNativeJointFineNoiseFirstZero432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    steps row cut hcd hκs hδ hsmall hQpos hc
  have hg1:=rawTopNativeCoarseBareActionFirstZero432 (N:=N) (M:=M) (step:=step) steps row cutC hcd'
  have hF:F=f-g:=rfl
  refine ⟨by rw [hF];exact hf.sub hg,?_,?_⟩
  · rw [hF,iteratedFDeriv_sub_apply (hf.of_le (by norm_num)) (hg.of_le (by norm_num)),hf1,hg1,sub_zero]
  · intro p w B
    have h2h3:=rawTopNativeJointFineNoiseQuadraticCubic432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      ψ hψ he hδ hsmall hQpos J steps hA hJ κmin hmin hκ row hRow cut
      (rawTopOriginalJointFine432 N M w) (rawTopOriginalJointFrame432 N M w) B
    have hp:rawTopNativeJointStrike432 (N:=N) (M:=M) (rawTopOriginalJointFine432 N M w) (rawTopOriginalJointFrame432 N M w) B=p:=
      rawTopNativePackUnpackJoint432 p
    dsimp only at h2h3
    rw [hp] at h2h3
    have hc2hc3:=rawTopNativeCoarseBareActionQuadraticCubic432 (N:=N) (M:=M) J' steps hA' hJ' κmin hmin hκ' row hRow' cutC p
    constructor
    · rw [hF,iteratedFDeriv_sub_apply (hf.of_le (by norm_num)) (hg.of_le (by norm_num))]
      change (iteratedFDeriv ℝ 2 f 0 (fun _=>p)-iteratedFDeriv ℝ 2 g 0 (fun _=>p))/2=_
      rw [sub_div]
      have hh:=h2h3.1
      norm_num at hh
      rw [hh,hc2hc3.1]
      rfl
    · rw [hF,iteratedFDeriv_sub_apply hf hg]
      change (iteratedFDeriv ℝ 3 f 0 (fun _=>p)-iteratedFDeriv ℝ 3 g 0 (fun _=>p))/6=_
      rw [sub_div]
      have hh:=h2h3.2
      norm_num at hh
      rw [hh,hc2hc3.2]
      rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCoarseBareActionFirstZero432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointResidualTaylor432
