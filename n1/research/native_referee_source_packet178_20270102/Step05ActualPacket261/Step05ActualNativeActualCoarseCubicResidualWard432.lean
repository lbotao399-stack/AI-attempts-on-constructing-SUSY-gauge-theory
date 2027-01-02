import Step05ActualNativeActualP2ResidualNonneg432
import Step05ActualNativeActualA0CubicWard432
import Step05ActualNativeCoarseResidualTaylor432
import Step05ActualNativeQuadraticGaugeOrbit432
import Step05ActualNativePositiveQuadraticNullHessian432

/-! True original coarse cubic residual Ward identity: exact real
quadratic Schur subtraction makes the full actual residual Hessian
nonnegative and zero at the literal A0 stationary representative.
The actual simultaneous outgoing gauge orbit preserves the residual.
Its tangent is another zero of the same physical Hessian, hence
gauge-equivalent to the literal shifted A0 representative by the
proved actual kernel, and the already proved fine stationary Ward
identifies their actual cubic values. No coarse Ward callback. -/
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
set_option maxHeartbeats 1800000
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


theorem rawTopNativeActualCoarseCubicResidualWard432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (hParent:∀x:Site N.val,∃!i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x)
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκmin:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκhist:∀s∈steps,0<s.κ)
    (hL':3≤step.L)(hOdd':step.L%2=1)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)(hκs:κmin≤step.κ)
    (J':ℕ)(hA':ActualHistUniformAdmission432 J' (steps++[step]))(hJ':1≤J')
    (hκ':∀s∈steps++[step],κmin≤s.κ)(hRow':ActualOldHistUniformRowChoice432 J' κmin (rawTopOriginalOutputRow432 row))
    (hcd':0≤(rawTopOriginalOutputRow432 row).cdfine)
    (hcap':∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 (steps++[step]) (rawTopOriginalOutputRow432 row) z i j|))
    (cutC:RawTopOrdinaryCoordinate432 M)(old3:RawTopDirectC3Bank432)
    (B:RawTopPhysicalPotential432 M.val)(q:Site M.val×Fin 3→ℝ):
    let B':RawTopPhysicalPotential432 M.val:=fun e c=>B e c+q (e.1,c)-q (advance e.1 e.2,c)
    rawTopOriginalNativeOutputCubic432 N M G rad a b hδQ steps step row cut old3 B'-
      rawTopOrdinaryFineP3_432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 B'=
    rawTopOriginalNativeOutputCubic432 N M G rad a b hδQ steps step row cut old3 B-
      rawTopOrdinaryFineP3_432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 B:=by
  intro B'
  let F:=rawTopNativeJointResidualAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut cutC
  let v:=rawTopOriginalNativeStationaryTangent432 N M steps step B
  let A0:=fun j:Link N.val×Fin 3=>v (.inl j)
  let χ:=fun j:Site M.val×Fin 3=>v (.inr j)
  let B0:=fun j:Link M.val×Fin 3=>B j.1 j.2
  let p:=((A0,(χ,B0)):RawTopActualJointAllInput432 N M)
  let w:=rawTopNativeCoarseJointTangent432 (N:=N) (M:=M) A0 χ q B0
  let c:=rawTopNativeCoarseJointOrbit432 (N:=N) (M:=M) A0 χ q B0
  let wj:=rawTopNativeUnpackJoint432 w
  have hp:rawTopNativeUnpackJoint432 p=v:=by funext j;cases j <;> rfl
  have hpB:rawTopNativeUnpackCoarse432 p=B:=rfl
  have hwB:rawTopNativeUnpackCoarse432 w=B':=rfl
  have hwFine:rawTopOriginalJointFine432 N M wj=rawTopOriginalJointFine432 N M v:=rfl
  have hc:∀y,rawTopOriginalCenter432 G rad U0 y=1:=by
    intro y
    have hh:=he.self_of_nhds y
    rw [hψ0 y,actualOldFrameExpZero432] at hh
    rw [actualOldPhysicalInsertedFieldZero432] at hh
    exact hh.1
  have hT:=rawTopNativeJointResidualTaylor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ
    (he.mono fun a ha y=>(ha y).1) hc hδ hsmall hQpos J J' steps hA hJ κmin hmin hκmin row hRow cut
    hA' hJ' hκ' hRow' cutC hcd.le hcd' hκ.le
  have hP(Bp:RawTopPhysicalPotential432 M.val):=rawTopNativeActualP2ResidualNonneg432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos steps row cut hcd hκ hcap hMember hParent J hA hJ
    κmin hmin hκmin hRow hL hOdd hκhist hL' hOdd' hK hJK hKJ hκs J' hA' hJ' hκ' hRow' hcd' hcap' cutC Bp
  have hPos(x:RawTopActualJointAllInput432 N M):0 ≤ iteratedFDeriv ℝ 2 F 0 (fun _=>x):=by
    have h:= (hT.2.2 x).1
    have hh:=(hP (rawTopNativeUnpackCoarse432 x)).2 (rawTopNativeUnpackJoint432 x)
    change _= _ at h
    linarith only [h,hh]
  have hp0:iteratedFDeriv ℝ 2 F 0 (fun _=>p)=0:=by
    have h:=(hT.2.2 p).1
    rw [hp,hpB] at h
    have hh:=(hP B).1
    change rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut v B-
      rawTopOrdinaryFineP2_432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 B=0 at hh
    linarith only [h,hh]
  have hc0:c 0=0:=rawTopNativeCoarseJointOrbitZero432 A0 χ q B0
  have hcS:=rawTopNativeCoarseJointOrbitSmooth432 A0 χ q B0
  have hcD:=rawTopNativeCoarseJointOrbitDerivative432 A0 χ q B0
  have hc1:iteratedFDeriv ℝ 1 c 0 (fun _=>1)=w:=by
    rw [iteratedFDeriv_one_apply,hcD.hasFDerivAt.fderiv]
    simp [w]
  have hOrbit:(F∘c)=ᶠ[𝓝 (0:ℝ)]fun s=>F (s•p):=
    rawTopNativeCoarseResidualOrbitExact432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 χ q B0 rad a b hδQ steps row cut cutC hcap'
  have hw0:iteratedFDeriv ℝ 2 F 0 (fun _=>w)=0:=
    (rawTopNativeQuadraticGaugeOrbit432 F c p w (hT.1.of_le (by norm_num))
      (hcS.of_le (by norm_num)) hc0 hc1 hT.2.1 hOrbit).trans hp0
  have hC:=rawTopNativeStationaryCubicGaugeOrbit432 F c p w hT.1 (hcS.of_le (by simp))
    hc0 hc1 hT.2.1 (rawTopNativePositiveQuadraticNullHessian432 F hT.1 hPos w hw0 _) hOrbit
  have hwQ:rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut wj B'-
      rawTopOrdinaryFineP2_432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 B'=0:=by
    have h:=(hT.2.2 w).1
    rw [hwB] at h
    rw [hw0] at h
    linarith only [h]
  let v':=rawTopOriginalNativeStationaryTangent432 N M steps step B'
  let Q:=rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut
  have hv'0:rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut v' B'-
      rawTopOrdinaryFineP2_432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 B'=0:=(hP B').1
  have hEnergy:rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut wj B'-
      rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut v' B'=
        (1/2)*((wj-v')⬝ᵥ(Q*ᵥ(wj-v'))):=
    (rawTopNativeActualA0P2StationaryEnergy432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      ψ hψ0 hψ he hδ hsmall hQpos steps row cut hcd hκ hcap hMember hParent J hA hJ κmin hmin hκmin hRow
      hL hOdd hκhist hL' hOdd' hK hJK hKJ hκs B' wj).1
  have hzero:(wj-v')⬝ᵥ(Q*ᵥ(wj-v'))=0:=by linarith only [hwQ,hv'0,hEnergy]
  obtain ⟨r0,hr⟩:=rawTopNativeJointqKernelGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    ψ hψ0 hψ he hδ hsmall hQpos steps row cut hcd hκ hcap hMember (wj-v') hzero
  have hwj:wj=v'+rawTopOriginalRtot432 N M G*ᵥr0:=by rw [hr];abel
  have hward:=rawTopNativeActualA0CubicWard432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    ψ hψ0 hψ he hδ hsmall hQpos steps row cut hcd hκ hcap hMember hParent J hA hJ κmin hmin hκmin hRow
    hL hOdd hκhist hL' hOdd' hK hJK hKJ hκs old3 B' r0
  have hw3:rawTopOriginalNativeJointP3_432 N M G rad a b hδQ steps step row cut old3 wj B'=
      rawTopOriginalNativeJointP3_432 N M G rad a b hδQ steps step row cut old3 v' B':=by rw [hwj];exact hward
  have hCoeffP:=(hT.2.2 p).2
  have hCoeffW:=(hT.2.2 w).2
  rw [hp,hpB] at hCoeffP
  rw [hwB] at hCoeffW
  have hPrior:rawTopDirectC3Leading432 N cut 0 old3 (rawTopOriginalJointFine432 N M wj)=
      rawTopDirectC3Leading432 N cut 0 old3 (rawTopOriginalJointFine432 N M v):=by rw [hwFine]
  unfold rawTopOriginalNativeOutputCubic432
  change rawTopOriginalNativeJointP3_432 N M G rad a b hδQ steps step row cut old3 v' B'-
    rawTopOrdinaryFineP3_432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 B'=
    rawTopOriginalNativeJointP3_432 N M G rad a b hδQ steps step row cut old3 v B-
    rawTopOrdinaryFineP3_432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 B
  rw [←hw3]
  unfold rawTopOriginalNativeJointP3_432
  dsimp only
  linarith only [hCoeffP,hCoeffW,hC,hPrior]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCoarseCubicResidualWard432
