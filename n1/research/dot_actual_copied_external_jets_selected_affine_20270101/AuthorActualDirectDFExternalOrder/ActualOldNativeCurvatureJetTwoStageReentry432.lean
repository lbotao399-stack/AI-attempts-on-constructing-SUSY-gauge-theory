import Step05ActualNativeTwoStageInsertedWord432
import ActualOldPhysicalPathJetReentry432
import ActualOldNativeCurvatureJetDeltaRebound432
import ActualOldDirectReferenceDQCore432
/-! True original selected fine DF numerical row is the first
physical fine-link derivative of the exact two-stage signed face
word, at the same arbitrary externally inserted base. Uses actual
original pathJet recurrence, not a replacement tangent matrix. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "A"=>ActualFrameInput N.val

theorem actualOldNativeDirectLieBasis432(q:ActualOldDirectCol432 N):
    actualOldPhysicalLieInput432 (actualOldDirectFrameInput432 N q)=oneStoredColor q.1 q.2:=by
  classical
  rcases q with ⟨e0,c0⟩
  funext e
  by_cases h:e=e0
  · subst e
    unfold actualOldPhysicalLieInput432 actualOldDirectFrameInput432 actualFrameLie oneStoredColor
    simp only [Prod.mk.injEq,true_and]
    rw [Finset.sum_eq_single c0]
    · simp
    · intro c _ hc
      simp [hc]
    · simp
  · unfold actualOldPhysicalLieInput432 actualOldDirectFrameInput432 actualFrameLie oneStoredColor
    simp [h,Prod.mk.injEq]

def actualOldNativeCurvatureJetEntryCLM432(i j:Fin 2):Mat2→L[ℝ]ℂ:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun X=>X i j
    map_add':=by intros;rfl
    map_smul':=by intros;rfl }

theorem actualOldNativeTwoStagePathJetOne432(U:Config N.val)(x:Site N.val)(p:List Step)
    (a b:A):
    fderiv ℝ (rawTopNativeTwoStageWordMatrix432 U (rawTopNativePathDescriptors432 x p))
        (a,0) (0,b)=
      pathJet (actualOldPhysicalInsertedField432 U a) (actualOldPhysicalLieInput432 b) x p 1:=by
  let F:=rawTopNativeTwoStageWordMatrix432 U (rawTopNativePathDescriptors432 x p)
  have hF:ContDiff ℝ ⊤ F:=rawTopNativeTwoStageWordSmooth432 _ _
  have hB:HasDerivAt (fun t:ℝ=>t•b) b 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const b
  have hP:HasDerivAt (fun t:ℝ=>(a,t•b)) (0,b) 0:=(hasDerivAt_const _ _).prodMk hB
  have hD:HasFDerivAt F (fderiv ℝ F (a,0)) (a,0):=
    (hF.differentiable (by simp) _).hasFDerivAt
  have h:=hD.comp_hasDerivAt_of_eq 0 hP (by simp)
  ext i j
  let L:=actualOldNativeCurvatureJetEntryCLM432 i j
  have hE:=L.hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun t:ℝ=>F (a,t•b) i j)
    (fderiv ℝ F (a,0) (0,b) i j) 0 at hE
  have he:(fun t:ℝ=>F (a,t•b) i j)=
      (fun t:ℝ=>actualFramePathMatrix (actualOldPhysicalInsertedField432 U a) (t•b) x p i j):=by
    funext t
    exact congrArg (fun M:Mat2=>M i j)
      (rawTopNativeTwoStagePathMatrixExact432 U x p (a,t•b))
  rw [he] at hE
  exact hE.unique (actualOldPhysicalPathJetOne432 (actualOldPhysicalInsertedField432 U a) b x p i j)

theorem actualOldNativeCurvatureJetTwoStageReentry432(U:Config N.val)(x:Site N.val)
    (μ ν:Fin 4)(q:ActualOldDirectCol432 N)(c:Fin 3)(a:A):
    actualNativeCurvatureJet (actualOldPhysicalInsertedField432 U a) x μ ν q.1 q.2 c=
      colorCoeff (fderiv ℝ (rawTopNativeTwoStageWordMatrix432 U
        (rawTopNativePathDescriptors432 x (nativeSelectedFaceRoute μ ν)))
        (a,0) (0,actualOldDirectFrameInput432 N q)) c:=by
  unfold actualNativeCurvatureJet
  rw [actualOldNativeTwoStagePathJetOne432,actualOldNativeDirectLieBasis432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectLieBasis432
#print axioms Step17Source.Occupied.Marked.actualOldNativeTwoStagePathJetOne432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCurvatureJetTwoStageReentry432
