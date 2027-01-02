import Step05ActualNativeActualRegisteredResidualTensor432

/-! Exact original numbered relative mesh read equals the actual
rooted tensor coefficient symmetrized over ALL permutations of
the actual physical coarse link/axis/color slots. The literal
cut+1 inverse and last anchored zero slot are retained. -/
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


def rawTopNativeMeshReadSlot432(cutC:RawTopOrdinaryCoordinate432 M)(z:LiftVector)(i:Fin 4)(a:Fin 3):Z:=
  ((actualA0OriginalNativeSiteOfCoord432 (fun j=>(z j:ZMod M.val)-cutC j-1),i),a)

theorem rawTopNativeActualMeshUnitRead432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (cutF:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M)(z:LiftVector)(i:Fin 4)(c:Fin 3)(q:Z):
    rawTopOriginalMeshUnit432 step
      (rawTopNativeOriginalRegisteredMesh432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ cutF cutC)
      z i c q.1 q.2=(Pi.single (rawTopNativeMeshReadSlot432 (M:=M) cutC z i c) (1:ℝ):Z→ℝ) q:=by
  unfold rawTopOriginalMeshUnit432 rawTopNativeOriginalRegisteredMesh432 rawTopNativeMeshReadSlot432
  rcases q with ⟨e,a'⟩
  simp only [Pi.single_apply,Prod.mk.injEq]

theorem rawTopNativeActualMeshPolarizedRootTensor432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (cutF:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M)
    {K:ℕ}{Rt:Type}[Fintype Rt](F:Rt→(Fin K→Z)→ℝ)(P:RawTopPhysicalPotential432 M.val→ℝ)
    (hP:∀B, P B=rawTopNativeTensorPolynomial432 F (fun q:Z=>B q.1 q.2))
    (z:Fin K→LiftVector)(i:Fin K→Fin 4)(c:Fin K→Fin 3):
    let D:=rawTopNativeOriginalRegisteredMesh432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ cutF cutC
    let p:=fun t:Fin K=>rawTopNativeMeshReadSlot432 (M:=M) cutC (z t) (i t) (c t)
    rawTopOriginalPolarized432 P (fun t=>rawTopOriginalMeshUnit432 step D (z t) (i t) (c t))=
      (∑σ:Equiv.Perm (Fin K),∑r:Rt,F r (p∘σ))/(K.factorial:ℝ):=by
  classical
  intro D p
  unfold rawTopOriginalPolarized432
  simp_rw [hP]
  have he(U:Finset (Fin K)):(fun q:Z=>∑t∈U,rawTopOriginalMeshUnit432 step D (z t) (i t) (c t) q.1 q.2)=
      (∑t∈U,(Pi.single (p t) (1:ℝ):Z→ℝ)):=by
    funext q
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro t _
    exact rawTopNativeActualMeshUnitRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ cutF cutC (z t) (i t) (c t) q
  simp_rw [he]
  exact rawTopNativeRootedTensorPolarization432 F p
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualMeshUnitRead432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualMeshPolarizedRootTensor432
