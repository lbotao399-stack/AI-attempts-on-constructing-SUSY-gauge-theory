import Step05ActualNativeActualCoarseCubicResidualWard432
import Step05ActualNativeActualRegisteredResidualTensor432
import Step05ActualNativeSymmetricRootedWard432

/-! Same original outgoing cubic Ward, now on every actual numbered coarse link tensor slot. -/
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
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "Vflat" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


local notation "Z"=>Link M.val×Fin 3
local instance actualCubicWardDecEq :DecidableEq Z:=Classical.decEq _
theorem rawTopNativeActualC3RootedWard432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (Vflat a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (Vflat a) y (rawTopOriginalCenter432 G rad (Vflat a) y))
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
    (old4:RawTopDirectC4Bank432)(u:ℝ)(hu:0<u)
    (hOld3:rawTopActualC3PriorWeighted432 old3 u)(hOld4:rawTopActualC4PriorWeighted432 old4 u)
    (hAbs:∀r:HistAlias step.L,∀i j:Fin 4,Summable (fun z:LiftVector=>|actualA0LiteralCenteredPhysicalCoeff432
      (actualOldDiagonalHistory432 steps) step r i j z|))
    (hs:∀e:Link M.val,ContDiffAt ℝ 4 (rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e) 0)
    (s:Fin 3)(p:Fin 3→Z)(qg:RawTopOriginalGaugeSite432 M):
    let T3:=rawTopNativeActualCoarseC3ResidualTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut cutC old3
    (∑j:Z,rawTopOriginalRfine432 M j qg * rawTopNativeSymRootedCoefficient432 T3 (Function.update p s j))=0:=by
  intro T3
  let g:Z→ℝ:=fun j=>rawTopOriginalRfine432 M j qg
  let q:Site M.val×Fin 3→ℝ:=Pi.single qg 1
  have hG(w:Z→ℝ):rawTopNativeTensorPolynomial432 T3 (w+g)=rawTopNativeTensorPolynomial432 T3 w:=by
    let B:RawTopPhysicalPotential432 M.val:=fun e c=>w (e,c)
    let B':RawTopPhysicalPotential432 M.val:=fun e c=>B e c+q (e.1,c)-q (advance e.1 e.2,c)
    have hB:(fun ec:Z=>B' ec.1 ec.2)=w+g:=by
      funext ec
      rcases ec with ⟨e,c⟩
      change w (e,c)+q (e.1,c)-q (advance e.1 e.2,c)=w (e,c)+rawTopOriginalRfine432 M (e,c) qg
      rcases qg with ⟨x,d⟩
      unfold q rawTopOriginalRfine432
      by_cases hc:c=d
      · simp [Pi.single_apply,Prod.mk.injEq,hc] <;> ring
      · simp [Pi.single_apply,Prod.mk.injEq,hc]
    have hP(V:RawTopPhysicalPotential432 M.val):rawTopOriginalC3Residual432 step steps row
        (rawTopNativeOriginalRegisteredMesh432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ cut cutC) old3 V=
        rawTopNativeTensorPolynomial432 T3 (fun ec:Z=>V ec.1 ec.2):=
      rawTopNativeActualCoarseC3ResidualPolynomial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
        J J' steps hA hJ κmin hmin hκmin row hRow hA' hJ' hκ' hRow' cut cutC old3 old4 u hu hOld3 hOld4 hAbs V hs
    have hWard:=rawTopNativeActualCoarseCubicResidualWard432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      ψ hψ0 hψ he hδ hsmall hQpos steps row cut hcd hκ hcap hMember hParent J hA hJ κmin hmin hκmin hRow
      hL hOdd hκhist hL' hOdd' hK hJK hKJ hκs J' hA' hJ' hκ' hRow' hcd' hcap' cutC old3 B q
    have hW:rawTopOriginalC3Residual432 step steps row
        (rawTopNativeOriginalRegisteredMesh432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ cut cutC) old3 B'=
        rawTopOriginalC3Residual432 step steps row
          (rawTopNativeOriginalRegisteredMesh432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ cut cutC) old3 B:=by
      rw [rawTopNativeActualRegisteredC3Residual432,rawTopNativeActualRegisteredC3Residual432]
      exact hWard
    rw [hP B',hP B,hB] at hW
    exact hW
  exact rawTopNativeSymRootedWardCoefficient432 T3 s p g hG
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC3RootedWard432
