import Step05ActualNativeJointGramPSD432
import Step05ActualNativeJointNoiseFullQuadratic432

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

def rawTopNativeBondReadMatrix432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1):
    Matrix (Link M.val×Fin 3) (RawTopOriginalJointTangent432 N M) ℝ:=
  fun ec j=>rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ec.1 ec.2
    (Pi.single j 1)

theorem rawTopNativeBondReadMatrixAction432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (p:Y)(ec:Link M.val×Fin 3):
    (rawTopNativeBondReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ*ᵥp) ec=
      rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ec.1 ec.2 p:=by
  classical
  let f:=rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ec.1 ec.2
  have heq:(∑j:RawTopOriginalJointTangent432 N M,p j • Pi.single j 1)=p:=by
    funext i
    cases i <;> simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,Fintype.sum_sum_type,Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm]
  unfold Matrix.mulVec dotProduct rawTopNativeBondReadMatrix432
  change (∑j:RawTopOriginalJointTangent432 N M,f (Pi.single j 1)*p j)=f p
  calc
    _=f (∑j:RawTopOriginalJointTangent432 N M,p j • Pi.single j 1):=by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,smul_eq_mul,mul_comm]
    _=f p:=congrArg f heq

theorem rawTopNativeP2Expansion432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0≤row.cdfine)(hκ:0≤step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))(p:Y)(B:RawTopPhysicalPotential432 M.val):
    let Q:=rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut
    let D:=rawTopNativeBondReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    let β:=fun ec:Link M.val×Fin 3=>B ec.1 ec.2
    rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut p B=
      (1/2)*(p⬝ᵥ(Q*ᵥp))-step.κ*(β⬝ᵥ(D*ᵥp))+(step.κ/2)*(β⬝ᵥβ):=by
  intro Q D β
  have heq:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a):=
    he.mono fun a ha y=>(ha y).1
  have hEnergy:(1/2)*(p⬝ᵥ(Q*ᵥp))=
      rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut p 0:=by
    unfold Q
    rw [rawTopNativeJointqGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
      steps row cut hcd hκ hcap,rawTopFiniteQuadraticEnergy432,rawTopNativeP2ReadMatrixEnergy432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos steps row cut hcd hκ hcap]
    ring
  rw [hEnergy]
  unfold rawTopOriginalNativeJointP2_432
  dsimp only
  rw [rawTopNativeJointNoiseFullQuadratic432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ rad ψ hψ0 hψ he hδ hsmall hQpos a b hδQ p B,
    rawTopNativeJointNoiseQuadratic432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ rad ψ hψ0 hψ he hδ hsmall hQpos a b hδQ p]
  simp_rw [rawTopNativeJointBondLinearRadial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ heq hδ hsmall hQpos]
  unfold dotProduct β D
  simp_rw [rawTopNativeBondReadMatrixAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ]
  simp only [Fintype.sum_prod_type]
  simp_rw [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,pow_two]
  ring_nf
  simp_rw [←Finset.sum_mul]
  ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeP2Expansion432
