import ActualOldNativeCurvatureJetTwoStageReentry432
import ActualOldNativePhysicalRowReadSupport432
/-! Literal original DF depends only on the true stored background
reads of its actual four-link path. Use the exact two-stage word
at every independent fine insertion, then the actual first derivative.
Inactive copied interior external factors remain valid inner mark
occurrences; no deleting the independent fine onehot derivative. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff
variable {n:ℕ}[NeZero n]

theorem actualOldNativeDescriptorRouteStoredMem432(x:Site n)(p:List Step)
    (d:RawTopNativePhysicalDescriptor432 n)(hd:d∈rawTopNativePathDescriptors432 x p):
    d.1∈routeStoredLinks x p:=by
  induction p generalizing x with
  | nil=>simp [rawTopNativePathDescriptors432] at hd
  | cons s p ih=>
    simp only [rawTopNativePathDescriptors432,List.mem_cons] at hd
    rcases hd with h|h
    · subst d
      cases s <;> simp [rawTopNativeStepDescriptor432,routeStoredLinks,routeStoredLink]
    · have h0:=ih (stepEnd x s) h
      exact by simp [routeStoredLinks,h0]

theorem actualOldNativeTwoStageWordLocal432(U V:Config n)
    (ds:List (RawTopNativePhysicalDescriptor432 n))
    (h:∀d∈ds,U d.1=V d.1):
    rawTopNativeTwoStageWordMatrix432 U ds=rawTopNativeTwoStageWordMatrix432 V ds:=by
  funext a
  rw [rawTopNativeTwoStageWordMatrixGroup432,rawTopNativeTwoStageWordMatrixGroup432]
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro d hd
  unfold rawTopNativeInsertedDescriptorGroup432 actualOldPhysicalInsertedField432
  rw [h d hd]

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualOldNativeDirectDFReadLocal432(U V:Config N.val)(f:RegisteredFace N.val)
    (q:ActualOldDirectCol432 N)(c:Fin 3)
    (h:∀e∈actualOldOrdinaryFacePotential432 f,U e=V e):
    actualNativeCurvatureJet U f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) q.1 q.2 c=
      actualNativeCurvatureJet V f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) q.1 q.2 c:=by
  let p:=nativeSelectedFaceRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)
  let ds:=rawTopNativePathDescriptors432 f.1 p
  have hd(d:RawTopNativePhysicalDescriptor432 N.val)(hm:d∈ds):U d.1=V d.1:=by
    apply h
    simpa [actualOldOrdinaryFacePotential432,p] using actualOldNativeDescriptorRouteStoredMem432 f.1 p d hm
  have he:=actualOldNativeTwoStageWordLocal432 U V ds hd
  have hU:=actualOldNativeCurvatureJetTwoStageReentry432 N U f.1 (orderedFaceAxis f.2 0)
    (orderedFaceAxis f.2 1) q c 0
  have hV:=actualOldNativeCurvatureJetTwoStageReentry432 N V f.1 (orderedFaceAxis f.2 0)
    (orderedFaceAxis f.2 1) q c 0
  rw [actualOldPhysicalInsertedFieldZero432] at hU hV
  rw [hU,hV]
  change colorCoeff (fderiv ℝ (rawTopNativeTwoStageWordMatrix432 U ds) (0,0) (0,actualOldDirectFrameInput432 N q)) c=
    colorCoeff (fderiv ℝ (rawTopNativeTwoStageWordMatrix432 V ds) (0,0) (0,actualOldDirectFrameInput432 N q)) c
  rw [he]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDescriptorRouteStoredMem432
#print axioms Step17Source.Occupied.Marked.actualOldNativeTwoStageWordLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectDFReadLocal432
