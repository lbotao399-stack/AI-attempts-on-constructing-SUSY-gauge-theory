import Step05ActualNativeActualCoarseOutgoingRootPin432
import Step05ActualNativeA0AdmittedAllStrike432

/-! Original complete coarse stationary output weighted root and pin
prices on the same actual physical registered source. Choose width and
all cap constants from fixed stage/history/branch data before period,
with no independent A0, Q0 inverse or physical tensor bound callback. -/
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
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "X" => RawTopActualJointAllInput432 N M
local notation "Y"=>RawTopOriginalJointTangent432 N M→ℝ



local notation "H"=>RawTopOrdinarySignedChannel432
local notation "R"=>H×Site N.val
local notation "W"=>RawTopNativeJointAllSlot432 N M
local instance :DecidableEq W:=Classical.decEq _
local instance :DecidableEq (Link M.val×Fin 3):=Classical.decEq _
local notation "cent"=>(fun (_:Fin 4)=>(((step.L-1)/2:ℕ):ZMod N.val))

open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeInverseShell851
open scoped Matrix.Norms.L2Operator
local instance actualOutgoingFullPriceMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Dsample"=>Fin step.J→(Fin 4→Fin step.L)
local notation "Ssample"=>Dsample→(Fin 3→ℝ)


open XuGap.ActualResolventExponential851 XuGap.ActualPhysicalFlatSymbolEntry851
local instance :DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _
theorem rawTopNativeActualCoarseOutgoingPriceComplete432(ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
    (h0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (hUniq:∀ᶠ p in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:FrameVec I)),
        actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(hδQ:(G).δQ≤1)
    (P:ℕ)(hLift:∀i j,|T.lift i j|≤(P:ℤ))(hL:step.L≤8*P)
    (φ:Ssample→(Fin 3→ℝ))(hφ0:φ 0=0)(hφ:ContDiffAt ℝ ⊤ φ 0)(rad:ℝ)
    (hUnique:∀ᶠ v in 𝓝 (0:Ssample),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (φ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (φ v))
    (a:Site M.val→TagA)(b:Link M.val→TagB)
    (ψc:Site M.val→A→(Fin 3→ℝ))(hψc0:∀y,ψc y 0=0)(hψc:∀y,ContDiffAt ℝ ⊤ (ψc y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψc y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (S:ℕ)(hSite:∀i:I,(canonicalRoute (T.lift i)).length≤S)
    (hParent:∀x:Site N.val,∃!i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x)
    (K:ℕ)(hLen:∀y i j o,((G).pairPath y i j o).length≤K)
    (hOdd:step.L%2=1)(hL':3≤step.L)(hK:4≤step.J)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (hJK:step.J≤J)(hKJ:J≤step.J+1)(hκs:κmin≤step.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0<row.cdfine)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(u:ℝ)(hu:0<u)
    (hOld3:rawTopActualC3PriorWeighted432 old3 u)(hOld4:rawTopActualC4PriorWeighted432 old4 u):
    let η:=actualOldHistUniformContourWidth432 J κmin row/4
    let ρP:=min (η/64) (u/48)
    let D0:=rawTopNativeActualNoiseFactorConst432 (step:=step) ψ h0 hψ φ hφ*(1+P+step.L:ℝ)
    let B:=fun k:ℕ=>(rawTopNativeActualNoiseTraceConst432*D0)^k/(k.factorial:ℝ)
    let K3:=(Real.exp ρP)^3*(rawTopNativeActualFineCubicBudget432 J κmin row)+
        (Real.exp ρP)^3*rawTopNativePriorC3LeadingBudget432 u old3+
        rawTopNativeActualNoiseRootPinBudget432 (step:=step) P 3 ρP (B 3) step.κ
    let K4:=(Real.exp ρP)^4*rawTopNativeActualFineQuarticBudget432 J κmin row+
        ((Real.exp ρP)^4*rawTopNativePriorC3QuarticBudget432 u old3+(Real.exp ρP)^4*rawTopNativePriorC4LeadingBudget432 u old4)+
        rawTopNativeActualNoiseRootPinBudget432 (step:=step) P 4 ρP (B 4) step.κ
    let w:=actualOldNativeA0UniformWidth432 J step.J κmin
    let ηA:=w/2
    let BA:=Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
      (∑'z:ℤ,actualHistIntegerWeight432 z)^4/(step.L:ℝ)
    let HA:=∑'z:LiftVector,Real.exp (-(ηA/2)*(actualOrdinaryEllCoverLength432 z:ℝ))
    let KA:=max (BA*HA*(12*nativeShellConstant (ηA/4))) (BA*HA*(3*(4*(step.L:ℝ)^4+1)*nativeShellConstant (ηA/4)))
    let σQ:=min (rawTopNativeL0WeightRate432 step) (actualOldHistUniformContourWidth432 J κmin row/8)
    let CQ:=rawTopNativePhysicalQ0WeightedCap432 step J κmin row S K (Fintype.card I)
    let EQ:=rawTopNativePhysicalQ0EnergyBound432 step row K (Fintype.card I)
    let m:=(1+EQ)⁻¹
    let U:=CQ+2
    let ξ:=(U-m)/U
    let WQ:=1+CQ/U
    let γ:=splitRate σQ WQ ξ
    let KI:=(U⁻¹*splitConstant σQ WQ ξ)*(3*(4*(step.L:ℝ)^4+1)*nativeShellConstant (γ/2))
    let ρ:=min (ρP/4) (min (ηA/4) (γ/4))
    let K0:=max KA 0+1
    0<ρ∧
    rawTopNativeRootPinBound432 (rawTopNativeActualPhysicalCubicAnchor432 (N:=N) (M:=M) (step:=step) cut)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) ρ
      (rawTopNativeActualCoarseCubicTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3) (K3*K0^3)∧
    rawTopNativeRootPinBound432 (rawTopNativeActualCoarseQuarticAnchor432 (N:=N) (M:=M) (step:=step) cut)
      (rawTopNativeCoarseSourceAnchor432 (M:=M)) ρ
      (rawTopNativeActualCoarseQuarticTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3 old4)
      (K4*K0^4+|(-(1/2:ℝ))| *((3*K3)*((3*K3)*KI)*K0^4)):=by
  intro η ρP D0 B K3 K4 w ηA BA HA KA σQ CQ EQ m U ξ WQ γ KI ρ K0
  have hP:=rawTopNativeActualPhysicalRootedP3P4Price432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    ψ h0 hψ hUniq hδ hsmall hQpos hδQ P hLift hL φ hφ0 hφ rad hUnique a b J steps hA hJ κmin hmin hκ row hRow cut
    old3 old4 u hu hOld3 hOld4
  have hA0:=rawTopNativeA0AdmittedAllStrike432 (N:=N) (M:=M) J steps step hNM hA hJ hOdd hL' hK hJK hKJ κmin hmin hκ hκs
  have hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|):=by
    intro i j
    obtain ⟨hη,hs,_⟩:=actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκ row hRow i j
    apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) _ hs
    intro z
    change |actualOldLiteralEllCoeff432 steps row z i j|≤_
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))
  have hI:=rawTopNativeActualQ0WeightedInverse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    rad a b hδQ ψc hψc0 hψc he hδ hsmall hQpos hMember S hSite hParent K hLen J steps hA hJ κmin hmin hκ
    row hRow hcap cut hcd (hmin.trans_le hκs)
  have hρP:0<ρP:=hP.1
  have hηA:0<ηA:=hA0.1
  have hγ:0<γ:=hI.1
  have hρ:0<ρ:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hρ3:4*ρ≤ρP:=by have h:min (ρP/4) (min (ηA/4) (γ/4))≤ρP/4:=min_le_left _ _;unfold ρ;linarith
  have hρ4:ρ≤ρP:=by linarith
  have hρA:ρ≤ηA/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hρI:2*ρ≤γ/2:=by have h:ρ≤γ/4:=(min_le_right _ _).trans (min_le_right _ _);linarith
  have hP3:=rawTopNativeRootPinWeak432 _ _ (4*ρ) ρP hρ3 _ K3 hP.2.1
  have hP4:=rawTopNativeRootPinWeak432 _ _ ρ ρP hρ4 _ K4 hP.2.2
  have hAW:=rawTopNativeRectCapDowngrade432 _ _ (ηA/4) ρ hρA _ K0 hA0.2.1
  have hIW:=rawTopNativeRectCapDowngrade432 _ _ (γ/2) (2*ρ) hρI _ KI hI.2
  exact ⟨hρ,rawTopNativeActualCoarseOutgoingRootPin432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    rad a b hδQ steps row cut old3 old4 ρ K3 K4 K0 KI hρ.le hP3 hP4 hAW hIW⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCoarseOutgoingPriceComplete432
