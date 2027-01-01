import Step05ActualNativeActualQ0UniformResolvent432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
open XuGap.ActualNativeAdditiveAxialCurl851
open XuGap.ActualNativeInverseShell851
open XuGap.ActualResolventExponential851 XuGap.ActualPrincipalPathPower851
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
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ
local instance actualq0weightedinverseMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


theorem rawTopNativeActualQ0WeightedInverse432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (S:ℕ)(hSite:∀i:I,(canonicalRoute (T.lift i)).length≤S)
    (hParent:∀x:Site N.val,∃!i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x)
    (K:ℕ)(hLen:∀y i j o,((G).pairPath y i j o).length≤K)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκmin:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (cut:RawTopOrdinaryCoordinate432 N)(hcd:0<row.cdfine)(hκ:0<step.κ):
    let ηL:=rawTopNativeL0WeightRate432 step
    let ηE:=actualOldHistUniformContourWidth432 J κmin row/8
    let σ:=min ηL ηE
    let a0:=rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
    let C:=rawTopNativePhysicalQ0WeightedCap432 step J κmin row S K (Fintype.card I)
    let E:=rawTopNativePhysicalQ0EnergyBound432 step row K (Fintype.card I)
    let m:=(1+E)⁻¹
    let U:=C+2
    let q:=(U-m)/U
    let W:=1+C/U
    let γ:=splitRate σ W q
    let Q0:=rawTopOriginalQ0432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut
    let Cinv:=U⁻¹*splitConstant σ W q
    let KI:=Cinv*(3*(4*(step.L:ℝ)^4+1)*nativeShellConstant (γ/2))
    0<γ∧rawTopNativeRectCap432 a0 a0 (γ/2) Q0⁻¹ KI:=by
  classical
  intro ηL ηE σ a0 C E m U q W γ Q0 Cinv KI
  obtain ⟨hγ,hCinv,hInv⟩:=rawTopNativeActualQ0UniformResolvent432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
    hMember S hSite hParent K hLen J steps hA hJ κmin hmin hκmin row hRow hcap cut hcd hκ
  have hS:0≤nativeShellConstant (γ/2):=tsum_nonneg (fun _=>by positivity)
  have hKI:0≤KI:=by unfold KI;positivity
  have hp(i j:RawTopOriginalJointTangent432 N M):rawTopNativeRectWeight432 a0 a0 (γ/2) Q0⁻¹ i j≤
      Cinv*Real.exp (-(γ/2)*dist (a0 i) (a0 j)):=by
    unfold rawTopNativeRectWeight432
    refine (mul_le_mul_of_nonneg_left (hInv i j) (Real.exp_nonneg _)).trans_eq ?_
    rw [show Real.exp (γ/2*dist (a0 i) (a0 j))*(Cinv*Real.exp (-γ*dist (a0 i) (a0 j)))=
      Cinv*(Real.exp (γ/2*dist (a0 i) (a0 j))*Real.exp (-γ*dist (a0 i) (a0 j))) by ring,
      ←Real.exp_add]
    congr 1
    ring
  refine ⟨hγ,hKI,?_,?_⟩
  · intro i
    refine (Finset.sum_le_sum (fun j _=>hp i j)).trans ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (rawTopNativeJointCellShell432 (hNM:=hNM) (γ/2) (by linarith) (a0 i)) hCinv
  · intro j
    refine (Finset.sum_le_sum (fun i _=>hp i j)).trans ?_
    rw [←Finset.mul_sum]
    simp_rw [dist_comm _ (a0 j)]
    exact mul_le_mul_of_nonneg_left (rawTopNativeJointCellShell432 (hNM:=hNM) (γ/2) (by linarith) (a0 j)) hCinv

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualQ0WeightedInverse432
