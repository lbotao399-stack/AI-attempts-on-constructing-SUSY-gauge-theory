import Step05ActualNativeActualMeshAnchoredPolynomial432
import Step05ActualNativeActualCoarseResidualRootPin432

/-! Literal original mesh numbered C3/C4 coefficient reads populated by the genuine actual rooted residual tensor. -/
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
local instance meshReadInnerFintype:Fintype (((R⊕(R⊕R))⊕Link M.val)⊕RawTopOriginalJointTangent432 N M):=inferInstance
local instance meshReadOuterFintype:Fintype (CR⊕CR):=inferInstance

theorem rawTopNativeActualC3MeshReadRooted432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (J J':ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hA':ActualHistUniformAdmission432 J' (steps++[step]))(hJ':1≤J')(hκ':∀s∈steps++[step],κmin≤s.κ)
    (hRow':ActualOldHistUniformRowChoice432 J' κmin (rawTopOriginalOutputRow432 row))
    (cutF:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(u:ℝ)(hu:0<u)
    (hOld3:rawTopActualC3PriorWeighted432 old3 u)(hOld4:rawTopActualC4PriorWeighted432 old4 u)
    (hAbs:∀r:HistAlias step.L,∀i j:Fin 4,Summable (fun z:LiftVector=>|actualA0LiteralCenteredPhysicalCoeff432
      (actualOldDiagonalHistory432 steps) step r i j z|))
    (hs:∀e:Link M.val,ContDiffAt ℝ 4 (rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e) 0)
    (z:Fin 2→LiftVector)(i:Fin 3→Fin 4)(c:Fin 3→Fin 3):
    let D:=rawTopNativeOriginalRegisteredMesh432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ cutF cutC
    let F:=rawTopNativeActualCoarseC3ResidualTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF cutC old3
    rawTopOriginalC3MeshRead432 step steps row D old3 z i c=
      rawTopNativeTranslatedAnchoredCoefficient432 (fun j=>-cutC j-1)
        (rawTopNativePeriodizeLiftJet432 (n:=M.val) ((0,i (Fin.last 2)),c (Fin.last 2))) F
        (fun j:Fin 2=>rawTopNativePeriodizeLiftJet432 (n:=M.val) ((z j,i j.castSucc),c j.castSucc)):=by
  intro D F
  have hP(B:RawTopPhysicalPotential432 M.val):rawTopOriginalC3Residual432 step steps row D old3 B=
      rawTopNativeTensorPolynomial432 F (fun q:Z=>B q.1 q.2):=
    rawTopNativeActualCoarseC3ResidualPolynomial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      J J' steps hA hJ κmin hmin hκ row hRow hA' hJ' hκ' hRow' cutF cutC
      old3 old4 u hu hOld3 hOld4 hAbs B hs
  unfold rawTopOriginalC3MeshRead432
  exact rawTopNativeActualMeshAnchoredPolynomial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ cutF cutC F _ hP z i c

theorem rawTopNativeActualC4MeshReadRooted432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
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
    (hs:∀e:Link M.val,ContDiffAt ℝ 4 (rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e) 0)
    (z:Fin 3→LiftVector)(i:Fin 4→Fin 4)(c:Fin 4→Fin 3):
    let D:=rawTopNativeOriginalRegisteredMesh432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ cutF cutC
    let F:=rawTopNativeActualCoarseC4ResidualTensor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cutF cutC old3 new3 old4
    rawTopOriginalC4MeshRead432 step steps row D old3 new3 old4 z i c=
      rawTopNativeTranslatedAnchoredCoefficient432 (fun j=>-cutC j-1)
        (rawTopNativePeriodizeLiftJet432 (n:=M.val) ((0,i (Fin.last 3)),c (Fin.last 3))) F
        (fun j:Fin 3=>rawTopNativePeriodizeLiftJet432 (n:=M.val) ((z j,i j.castSucc),c j.castSucc)):=by
  intro D F
  have hP(B:RawTopPhysicalPotential432 M.val):rawTopOriginalC4Residual432 step steps row D old3 new3 old4 B=
      rawTopNativeTensorPolynomial432 F (fun q:Z=>B q.1 q.2):=
    rawTopNativeActualCoarseC4ResidualPolynomial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      J J' steps hA hJ κmin hmin hκ row hRow hA' hJ' hκ' hRow' cutF cutC
      old3 new3 old4 u hu hOld3 hOld4 hNew3 hAbs B hs
  unfold rawTopOriginalC4MeshRead432
  exact rawTopNativeActualMeshAnchoredPolynomial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ cutF cutC F _ hP z i c

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC3MeshReadRooted432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC4MeshReadRooted432
