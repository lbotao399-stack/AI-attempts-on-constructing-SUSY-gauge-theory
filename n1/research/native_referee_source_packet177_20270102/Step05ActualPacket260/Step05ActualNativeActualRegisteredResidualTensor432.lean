import Step05ActualNativeActualRegisteredMeshRebind432
import Step05ActualNativeSignedPhysicalPolynomial432
import Step05ActualNativeRootedTensorPolarization432

/-! Genuine original outgoing C3 and C4 residuals use the SAME
coarse stationary tensor plus the actual appended bare fine row;
degree four subtracts exactly the fresh C3 transport residual.
No additional fit, no dropped original signed roster. -/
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
local notation "cent"=>(fun (_:Fin 4)=>(((step.L-1)/2:ℕ):ZMod N.val))



local notation "Z"=>Link M.val×Fin 3
local instance :DecidableEq Z:=Classical.decEq _


local notation "Mesh"=>RawTopOriginalOrdinaryMesh432 (Patch:=I) (Order:=FrameOrder)
  (TagA:=TagA) (TagB:=TagB) (Box:=Fin 4→Fin step.L)
  (Edge:=ActualOldRawPatchEdge432 T.lift) (Face:=ActualOldRawPatchFace432 T.lift) step


local notation "CR"=>RawTopOrdinarySignedChannel432×Site M.val
local instance residualInnerFintype:Fintype (((R⊕(R⊕R))⊕Link M.val)⊕RawTopOriginalJointTangent432 N M):=inferInstance
local instance residualOuterFintype:Fintype (CR⊕CR):=inferInstance

def rawTopNativeActualCoarseC3ResidualTensor432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cutF:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M)
    (old3:RawTopDirectC3Bank432):(((R⊕R)⊕Link M.val)⊕CR)→(Fin 3→Z)→ℝ:=
  rawTopNativeTensorRootSum432
    (rawTopNativeActualCoarseCubicTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF old3)
    (fun r q=>-(rawTopNativeSignedAverageRootTensor432 M (rawTopNativeFineP3RootTensor432 (steps++[step]) (rawTopOriginalOutputRow432 row)) cutC 0 r q))

def rawTopNativeActualCoarseC4ResidualTensor432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cutF:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M)
    (old3 new3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432):((((R⊕(R⊕R))⊕Link M.val)⊕RawTopOriginalJointTangent432 N M)⊕(CR⊕CR))→(Fin 4→Z)→ℝ:=
  rawTopNativeTensorRootSum432
    (rawTopNativeActualCoarseQuarticTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF old3 old4)
    (rawTopNativeTensorRootSum432
      (fun r q=>-(rawTopNativeSignedAverageRootTensor432 M (rawTopNativeFineP4RootTensor432 (steps++[step]) (rawTopOriginalOutputRow432 row)) cutC 0 r q))
      (fun r q=>-(rawTopNativeSignedAverageRootTensor432 M (rawTopNativeActualC3PriorQuarticTensor432 (N:=M) new3) cutC 0 r q)))

theorem rawTopNativeActualCoarseC3ResidualPolynomial432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (J J':ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hA':ActualHistUniformAdmission432 J' (steps++[step]))(hJ':1≤J')(hκ':∀s∈steps++[step],κmin≤s.κ)
    (hRow':ActualOldHistUniformRowChoice432 J' κmin (rawTopOriginalOutputRow432 row))
    (cutF:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(u:ℝ)(hu:0<u)
    (hOld3:rawTopActualC3PriorWeighted432 old3 u)(hOld4:rawTopActualC4PriorWeighted432 old4 u)
    (hAbs:∀r:HistAlias step.L,∀i j:Fin 4,Summable (fun z:LiftVector=>|actualA0LiteralCenteredPhysicalCoeff432
      (actualOldDiagonalHistory432 steps) step r i j z|))
    (B:RawTopPhysicalPotential432 M.val)
    (hs:∀e:Link M.val,ContDiffAt ℝ 4 (rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e) 0):
    rawTopOriginalC3Residual432 step steps row
      (rawTopNativeOriginalRegisteredMesh432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ cutF cutC) old3 B=
        rawTopNativeTensorPolynomial432 (rawTopNativeActualCoarseC3ResidualTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
          rad a b hδQ steps row cutF cutC old3) (fun q:Z=>B q.1 q.2):=by
  rw [rawTopNativeActualRegisteredC3Residual432]
  have hOut:rawTopOriginalNativeOutputCubic432 N M G rad a b hδQ steps step row cutF old3 B=
      rawTopNativeTensorPolynomial432 (rawTopNativeActualCoarseCubicTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF old3)
        (fun q:Z=>B q.1 q.2):=
    (rawTopNativeActualCoarseOutgoingTensorPolynomial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      J steps hA hJ κmin hmin hκ row hRow cutF old3 old4 u hu hOld3 hOld4 hAbs B hs).1
  have hBase:rawTopOrdinaryFineP3_432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 B=
      rawTopNativeTensorPolynomial432 (rawTopNativeSignedAverageRootTensor432 M
        (rawTopNativeFineP3RootTensor432 (steps++[step]) (rawTopOriginalOutputRow432 row)) cutC 0) (fun q:Z=>B q.1 q.2):=by
    exact rawTopNativeSignedFineP3Polynomial432 M J' (steps++[step]) hA' hJ' κmin hmin hκ' (rawTopOriginalOutputRow432 row) hRow' cutC 0 B
  rw [hOut,hBase]
  unfold rawTopNativeActualCoarseC3ResidualTensor432
  rw [rawTopNativeTensorRootSumPolynomial432]
  have he:(fun r q=>-(rawTopNativeSignedAverageRootTensor432 M
      (rawTopNativeFineP3RootTensor432 (steps++[step]) (rawTopOriginalOutputRow432 row)) cutC 0 r q))=
    (fun r q=>(-1:ℝ)*rawTopNativeSignedAverageRootTensor432 M
      (rawTopNativeFineP3RootTensor432 (steps++[step]) (rawTopOriginalOutputRow432 row)) cutC 0 r q):=by funext r q;ring
  rw [he,rawTopNativeTensorPolynomialScale432]
  ring

theorem rawTopNativeActualCoarseC4ResidualPolynomial432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (J J':ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hA':ActualHistUniformAdmission432 J' (steps++[step]))(hJ':1≤J')(hκ':∀s∈steps++[step],κmin≤s.κ)
    (hRow':ActualOldHistUniformRowChoice432 J' κmin (rawTopOriginalOutputRow432 row))
    (cutF:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M)
    (old3 new3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(u:ℝ)(hu:0<u)
    (hOld3:rawTopActualC3PriorWeighted432 old3 u)(hOld4:rawTopActualC4PriorWeighted432 old4 u)
    (hNew3:rawTopActualC3PriorWeighted432 new3 u)
    (hAbs:∀r:HistAlias step.L,∀i j:Fin 4,Summable (fun z:LiftVector=>|actualA0LiteralCenteredPhysicalCoeff432
      (actualOldDiagonalHistory432 steps) step r i j z|))
    (B:RawTopPhysicalPotential432 M.val)
    (hs:∀e:Link M.val,ContDiffAt ℝ 4 (rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e) 0):
    rawTopOriginalC4Residual432 step steps row
      (rawTopNativeOriginalRegisteredMesh432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ cutF cutC) old3 new3 old4 B=
        rawTopNativeTensorPolynomial432 (rawTopNativeActualCoarseC4ResidualTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
          rad a b hδQ steps row cutF cutC old3 new3 old4) (fun q:Z=>B q.1 q.2):=by
  rw [rawTopNativeActualRegisteredC4Residual432]
  have hOut:rawTopOriginalNativeOutputQuartic432 N M G rad a b hδQ steps step row cutF old3 old4 B=
      rawTopNativeTensorPolynomial432 (rawTopNativeActualCoarseQuarticTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF old3 old4)
        (fun q:Z=>B q.1 q.2):=
    (rawTopNativeActualCoarseOutgoingTensorPolynomial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      J steps hA hJ κmin hmin hκ row hRow cutF old3 old4 u hu hOld3 hOld4 hAbs B hs).2
  let Base:=rawTopNativeSignedAverageRootTensor432 M (rawTopNativeFineP4RootTensor432 (steps++[step]) (rawTopOriginalOutputRow432 row)) cutC 0
  let New:=rawTopNativeSignedAverageRootTensor432 M (rawTopNativeActualC3PriorQuarticTensor432 (N:=M) new3) cutC 0
  have hBase:rawTopOrdinaryFineP4_432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 B=
      rawTopNativeTensorPolynomial432 Base (fun q:Z=>B q.1 q.2):=by
    exact rawTopNativeSignedFineP4Polynomial432 M J' (steps++[step]) hA' hJ' κmin hmin hκ' (rawTopOriginalOutputRow432 row) hRow' cutC 0 B
  have hFresh:rawTopDirectC3Quartic432 M cutC 0 new3 B=rawTopNativeTensorPolynomial432 New (fun q:Z=>B q.1 q.2):=by
    exact rawTopNativeSignedPriorC3QuarticPolynomial432 M u hu new3 hNew3 cutC 0 B
  rw [hOut,hBase,hFresh]
  unfold rawTopNativeActualCoarseC4ResidualTensor432
  rw [rawTopNativeTensorRootSumPolynomial432,rawTopNativeTensorRootSumPolynomial432]
  change _=_+(rawTopNativeTensorPolynomial432 (fun r q=>-(Base r q)) _+
      rawTopNativeTensorPolynomial432 (fun r q=>-(New r q)) _)
  have he:(fun r q=>-(Base r q))=(fun r q=>(-1:ℝ)*Base r q):=by funext r q;ring
  have hf:(fun r q=>-(New r q))=(fun r q=>(-1:ℝ)*New r q):=by funext r q;ring
  rw [he,hf,rawTopNativeTensorPolynomialScale432,rawTopNativeTensorPolynomialScale432]
  ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCoarseC3ResidualPolynomial432

#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCoarseC4ResidualPolynomial432
