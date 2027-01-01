import Step05ActualNativeCompletedQ0Positive432
import Step05ActualNativeOriginalEmitterUnified432
import Step05ActualNativeP2StationarityReceiver432
import Step05ActualNativeStationaryAugmentedReceiver432
import Step05ActualNativeJointKernelGauge432
import Step05ActualNativeL0GaugeCompletionCore432
import Step05ActualNativeX0RtotGaugeIdentity432
import Step05ActualNativeCompletedGramPositive432
import ActualOldUniformEllWeightedCover432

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


theorem rawTopNativeActualQuarticExchange432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (hParent:∀x:Site N.val,∃!i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(B:RawTopPhysicalPotential432 M.val):
    let Q0:=rawTopOriginalQ0432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut
    let v:=rawTopOriginalNativeStationaryTangent432 N M steps step B
    let f:=rawTopOriginalNativeCubicForce432 N M G rad a b hδQ steps step row cut old3 B
    let u:=Q0⁻¹*ᵥf
    let P4:=rawTopOriginalNativeJointP4_432 N M G rad a b hδQ steps step row cut old3 old4 v B
    let C4:=rawTopOriginalNativeOutputQuartic432 N M G rad a b hδQ steps step row cut old3 old4 B
    Q0*ᵥu=f∧∀δ:RawTopOriginalJointTangent432 N M→ℝ,
      P4+(1/2)*(δ⬝ᵥ(Q0*ᵥδ))+f⬝ᵥδ=
        C4+(1/2)*((δ+u)⬝ᵥ(Q0*ᵥ(δ+u)))∧
      C4≤P4+(1/2)*(δ⬝ᵥ(Q0*ᵥδ))+f⬝ᵥδ∧
      (P4+(1/2)*(δ⬝ᵥ(Q0*ᵥδ))+f⬝ᵥδ=C4↔δ=-u):=by
  intro Q0 v f u P4 C4
  have hQ0:Q0.PosDef:=rawTopActualNativeQ0Positive432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
      steps row cut hcd hκ hcap hMember hParent
  have hu:Q0*ᵥu=f:=by
    unfold u
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ0.isUnit),Matrix.one_mulVec]
  have hC:C4=P4-(1/2)*(f⬝ᵥu):=rfl
  have hs:Q0ᵀ=Q0:=by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ0.isHermitian.eq
  refine ⟨hu,?_⟩
  intro δ
  have hcross:u⬝ᵥ(Q0*ᵥδ)=f⬝ᵥδ:=by
    rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,hs,hu]
  have hEq:P4+(1/2)*(δ⬝ᵥ(Q0*ᵥδ))+f⬝ᵥδ=
        C4+(1/2)*((δ+u)⬝ᵥ(Q0*ᵥ(δ+u))):=by
    rw [hC,Matrix.mulVec_add,dotProduct_add,add_dotProduct,add_dotProduct,hu,hcross]
    rw [dotProduct_comm δ f,dotProduct_comm u f]
    ring
  have hnon:0≤(δ+u)⬝ᵥ(Q0*ᵥ(δ+u)):=by
    simpa using hQ0.posSemidef.dotProduct_mulVec_nonneg (δ+u)
  refine ⟨hEq,by linarith only [hEq,hnon],?_⟩
  constructor
  · intro heq
    by_contra hn
    have hne:δ+u≠0:=by
      exact fun h=>hn (eq_neg_of_add_eq_zero_left h)
    have hpos:0<(δ+u)⬝ᵥ(Q0*ᵥ(δ+u)):=by
      simpa using hQ0.dotProduct_mulVec_pos hne
    linarith only [hEq,heq,hpos]
  · intro h
    rw [hEq,h,neg_add_cancel,Matrix.mulVec_zero,zero_dotProduct,mul_zero,add_zero]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualQuarticExchange432
