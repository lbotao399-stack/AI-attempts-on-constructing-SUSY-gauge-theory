import Step05ActualNativeActualA0P2StationaryEnergy432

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


theorem rawTopNativeActualJointP2StationaryCross432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (B:RawTopPhysicalPotential432 M.val)(v u:Y)
    (hNormal:rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut *ᵥv=
      step.κ • ((rawTopNativeBondReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ)ᵀ*ᵥ
        (fun ec:Link M.val×Fin 3=>B ec.1 ec.2))):
    rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut (v+u) B=
      rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut v B+
      rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut u 0:=by
  let Q:=rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut
  let D:=rawTopNativeBondReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
  let β:=fun ec:Link M.val×Fin 3=>B ec.1 ec.2
  let F:=step.κ • (Dᵀ*ᵥβ)
  have hQ:Q.PosSemidef:=rawTopNativeJointqPSD432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
    steps row cut hcd.le hκ.le hcap
  have hv:Q*ᵥv=F:=hNormal
  have hforce(p:Y):step.κ*(β⬝ᵥ(D*ᵥp))=F⬝ᵥp:=rawTopNativeP2LinearReadAdjoint432 D β p step.κ
  have hEqP2(p:Y):rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut p B=
      rawTopNativeAugmentedEnergy432 Q F p+(step.κ/2)*(β⬝ᵥβ):=by
    rw [rawTopNativeP2Expansion432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      ψ hψ0 hψ he hδ hsmall hQpos steps row cut hcd.le hκ.le hcap]
    change (1/2)*(p⬝ᵥ(Q*ᵥp))-step.κ*(β⬝ᵥ(D*ᵥp))+(step.κ/2)*(β⬝ᵥβ)=_
    rw [hforce]
    rfl
  have hU:rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut u 0=
      (1/2)*(u⬝ᵥ(Q*ᵥu)):=by
    rw [rawTopNativeP2Expansion432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      ψ hψ0 hψ he hδ hsmall hQpos steps row cut hcd.le hκ.le hcap]
    change (1/2)*(u⬝ᵥ(Q*ᵥu))-step.κ*((0:Link M.val×Fin 3→ℝ)⬝ᵥ(D*ᵥu))+
      (step.κ/2)*((0:Link M.val×Fin 3→ℝ)⬝ᵥ(0:Link M.val×Fin 3→ℝ))=_
    simp
  have hSub:((v+u)-v)=u:=add_sub_cancel_left v u
  have hE:rawTopNativeAugmentedEnergy432 Q F (v+u)-rawTopNativeAugmentedEnergy432 Q F v=
      (1/2)*(u⬝ᵥ(Q*ᵥu)):=by simpa only [hSub] using (rawTopNativeSemidefStationaryEnergy432 Q F v hQ hv (v+u)).1
  rw [hEqP2 (v+u),hEqP2 v,hU]
  linarith

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualJointP2StationaryCross432
