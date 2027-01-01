import Step05ActualNativeFineMultivarScalarSmooth432
import Step05ActualNativeRadialSignedFineScalar432
import Step05ActualNativeRawJointNoiseHomogeneous432
import Step05ActualNativeFiniteOrderLineCoefficient432
import Step05ActualNativeA0AdmittedActualNormal432

/-! Exact joint original fine+noise C^3 germ, with literal radial
P2 and P3 coefficients on the same actual physical input. Prior
C3 leading is treated separately by its actual gradient-neutral
trilinear bank. -/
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
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


open scoped NNReal ENNReal Matrix.Norms.L2Operator
local notation "X" => RawTopActualJointAllInput432 N M

def rawTopNativeJointFineExtractLM432:X→ₗ[ℝ](RawTopPhysicalPotential432 N.val) where
  toFun p:=fun e c=>p.1 (e,c)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def rawTopNativeJointFineExtractCLM432:X→L[ℝ](RawTopPhysicalPotential432 N.val):=
  rawTopNativeJointFineExtractLM432.toContinuousLinearMap

def rawTopNativeJointFineNoiseAction432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)(p:X):ℝ:=
  let center:RawTopOrdinaryCoordinate432 N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  rawTopNativeSignedFineGroupScalar432 N steps row cut center
    (rawTopPhysicalRealFrame432 (rawTopNativeJointFineExtractCLM432 p) 1)+
  rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ rad a b hδQ p

theorem rawTopNativeJointFineNoiseActionSmooth432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(cut:RawTopOrdinaryCoordinate432 N):
    ContDiffAt ℝ 3 (rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut) 0:=by
  unfold rawTopNativeJointFineNoiseAction432
  apply ContDiffAt.add
  · let L:=rawTopNativeJointFineExtractCLM432 (N:=N) (M:=M)
    have hf:=rawTopNativeSignedFineMultivarSmooth432 N J steps hA hJ κmin hmin hκ row hRow
      cut (fun _=>(((step.L-1)/2:ℕ):ZMod N.val))
    have hf':ContDiffAt ℝ 3 (fun u:RawTopPhysicalPotential432 N.val=>
      rawTopNativeSignedFineGroupScalar432 N steps row cut (fun _=>(((step.L-1)/2:ℕ):ZMod N.val)) (rawTopPhysicalRealFrame432 u 1)) (L 0):=by simpa using hf
    exact hf'.comp 0 L.contDiff.contDiffAt
  · exact (actualOldNativeRawJointNoiseMultivariateSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ a b hδ hsmall hQpos hδQ rad ψ hψ he).of_le (by simp)

theorem rawTopNativeJointFineNoiseActionRadial432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (fine:RawTopPhysicalPotential432 N.val)(χ:Site M.val→Fin 3→ℝ)(coarse:RawTopPhysicalPotential432 M.val)(s:ℝ):
    rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut
      (s • rawTopNativeJointStrike432 (N:=N) (M:=M) fine χ coarse)=
    rawTopOriginalPhysicalSignedFineScalar432 N steps row cut (fun _=>(((step.L-1)/2:ℕ):ZMod N.val)) fine s+
      rawTopOriginalJointNoiseScalar432 G step.κ rad a b hδQ fine χ coarse s:=by
  unfold rawTopNativeJointFineNoiseAction432
  rw [rawTopNativeJointNoiseFieldRadial432]
  have hF:rawTopPhysicalRealFrame432 (rawTopNativeJointFineExtractCLM432 (s • rawTopNativeJointStrike432 (N:=N) (M:=M) fine χ coarse)) 1=
      rawTopPhysicalRealFrame432 fine s:=by
    funext e
    unfold rawTopPhysicalRealFrame432
    congr 1
    funext c
    simp [rawTopNativeJointFineExtractCLM432,rawTopNativeJointFineExtractLM432,rawTopNativeJointStrike432,Prod.smul_fst,Pi.smul_apply,smul_eq_mul]
  rw [hF]
  dsimp only
  rw [rawTopNativeSignedFineGroupRealRead432]

theorem rawTopNativeJointFineNoiseTaylorSplit432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(cut:RawTopOrdinaryCoordinate432 N)
    (fine:RawTopPhysicalPotential432 N.val)(χ:Site M.val→Fin 3→ℝ)(coarse:RawTopPhysicalPotential432 M.val)
    (k:ℕ)(hk:k≤3):
    (iteratedFDeriv ℝ k (rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut) 0
      (fun _=>rawTopNativeJointStrike432 (N:=N) (M:=M) fine χ coarse))/(Nat.factorial k:ℝ)=
      rawTopNormalizedTaylor432 (rawTopOriginalPhysicalSignedFineScalar432 N steps row cut (fun _=>(((step.L-1)/2:ℕ):ZMod N.val)) fine) k+
      rawTopOriginalJointNoiseCoeff432 G step.κ rad a b hδQ fine χ coarse k:=by
  let center:RawTopOrdinaryCoordinate432 N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  let p:=rawTopNativeJointStrike432 (N:=N) (M:=M) fine χ coarse
  let F:=rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut
  let f:=rawTopOriginalPhysicalSignedFineScalar432 N steps row cut center fine
  let g:=rawTopOriginalJointNoiseScalar432 G step.κ rad a b hδQ fine χ coarse
  have hF:ContDiffAt ℝ k F 0:=(rawTopNativeJointFineNoiseActionSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    rad a b hδQ ψ hψ he hδ hsmall hQpos J steps hA hJ κmin hmin hκ row hRow cut).of_le (by exact_mod_cast hk)
  have hf0:ContDiffAt ℝ k (fun u:RawTopPhysicalPotential432 N.val=>rawTopNativeSignedFineGroupScalar432 N steps row cut center
      (rawTopPhysicalRealFrame432 u 1)) 0:=(rawTopNativeSignedFineMultivarSmooth432 N J steps hA hJ κmin hmin hκ row hRow cut center).of_le (by exact_mod_cast hk)
  have hfline:ContDiffAt ℝ k (fun s:ℝ=>rawTopNativeSignedFineGroupScalar432 N steps row cut center (rawTopPhysicalRealFrame432 (s•fine) 1)) 0:=by
    have h0:ContDiffAt ℝ k (fun u:RawTopPhysicalPotential432 N.val=>rawTopNativeSignedFineGroupScalar432 N steps row cut center
      (rawTopPhysicalRealFrame432 u 1)) ((0:ℝ)•fine):=by simpa using hf0
    have hL:ContDiffAt ℝ k (fun s:ℝ=>s•fine) 0:=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight fine).contDiff.contDiffAt
    exact h0.comp 0 hL
  have hf:ContDiffAt ℝ k f 0:=by
    convert hfline using 1
    funext s
    unfold f
    have hU:rawTopPhysicalRealFrame432 (s•fine) 1=rawTopPhysicalRealFrame432 fine s:=by
      funext e
      unfold rawTopPhysicalRealFrame432
      congr 1
      funext c
      simp [Pi.smul_apply,smul_eq_mul]
    rw [hU,rawTopNativeSignedFineGroupRealRead432]
  have hg0:=actualOldNativeRawJointNoiseMultivariateSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ a b hδ hsmall hQpos hδQ rad ψ hψ he
  have hgline:ContDiffAt ℝ k (fun s:ℝ=>rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ rad a b hδQ (s•p)) 0:=by
    have h0:ContDiffAt ℝ k (rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ rad a b hδQ) ((0:ℝ)•p):=by simpa using hg0.of_le (show (k:ℕ∞ω)≤⊤ by simp)
    have hL:ContDiffAt ℝ k (fun s:ℝ=>s•p) 0:=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight p).contDiff.contDiffAt
    have hcomp:ContDiffAt ℝ k ((rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
        step.κ rad a b hδQ) ∘ (fun s:ℝ=>s•p)) 0:=
      ContDiffAt.comp (g:=rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
        step.κ rad a b hδQ) (f:=fun s:ℝ=>s•p) 0 h0 hL
    exact hcomp
  have hg:ContDiffAt ℝ k g 0:=by
    convert hgline using 1
    funext s
    exact (rawTopNativeJointNoiseFieldRadial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ rad a b hδQ fine χ coarse s).symm
  have hrad:(fun s:ℝ=>F (s•p))=f+g:=by
    funext s
    exact rawTopNativeJointFineNoiseActionRadial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut fine χ coarse s
  change iteratedFDeriv ℝ k F 0 (fun _=>p)/_=_
  rw [←rawTopNativeFiniteOrderIteratedFDerivLineAtZero432 F p k hF,hrad,←rawTopNormalizedTaylorEq432,
    rawTopNormalizedTaylorAdd432 f g k hf hg]
  rw [rawTopNormalizedTaylorEq432]
  rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointFineNoiseActionSmooth432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointFineNoiseActionRadial432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointFineNoiseTaylorSplit432
