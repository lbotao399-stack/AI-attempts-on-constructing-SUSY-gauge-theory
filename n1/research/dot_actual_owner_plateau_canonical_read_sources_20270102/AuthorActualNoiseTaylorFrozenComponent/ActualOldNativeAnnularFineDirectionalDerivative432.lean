import ActualOldNativeCurvatureJetTwoStageReentry432
import Step05ActualNativeTwoStageGermSlices432
/-! The actual full fine coordinate direction is the sum of the
same original one-hot physical fine curvature-jet columns. The
row is the original signed four-edge face word on the same
copied field, with no newly fitted tangent. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "A"=>ActualFrameInput N.val

theorem actualOldNativeAnnularFineDirectionalDerivative432(U:Config N.val)(x:Site N.val)
    (μ ν:Fin 4)(c:Fin 3)(w:A):
    deriv (fun s:ℝ=>colorCoeff (actualFramePathMatrix U (s•w) x
      (nativeSelectedFaceRoute μ ν)) c) 0=
      ∑q:ActualOldDirectCol432 N,w q*actualNativeCurvatureJet U x μ ν q.1 q.2 c:=by
  let F:=rawTopNativeTwoStageWordMatrix432 U
    (rawTopNativePathDescriptors432 x (nativeSelectedFaceRoute μ ν))
  let L:=rawTopColorCoeffCLM432 c
  let P:A→L[ℝ](A×A):=(0:A→L[ℝ]A).prod (ContinuousLinearMap.id ℝ A)
  let J:A→L[ℝ]ℝ:=L.comp ((fderiv ℝ F (0,0)).comp P)
  have hF:ContDiff ℝ ⊤ F:=rawTopNativeTwoStageWordSmooth432 _ _
  have hline:HasDerivAt (fun s:ℝ=>F ((0:A),s•w)) (fderiv ℝ F (0,0) (0,w)) 0:=by
    have hb:HasDerivAt (fun s:ℝ=>s•w) w 0:=by
      have hb0:=(hasDerivAt_id (𝕜:=ℝ) 0).smul_const w
      rwa [one_smul] at hb0
    have hP:HasDerivAt (fun s:ℝ=>((0:A),s•w)) (0,w) 0:=(hasDerivAt_const _ _).prodMk hb
    have hD:HasFDerivAt F (fderiv ℝ F (0,0)) (0,0):=
      (hF.differentiable (by simp) _).hasFDerivAt
    exact hD.comp_hasDerivAt_of_eq 0 hP (by simp)
  have hscalar:=L.hasFDerivAt.comp_hasDerivAt 0 hline
  change HasDerivAt (fun s:ℝ=>L (F ((0:A),s•w))) (J w) 0 at hscalar
  have he:(fun s:ℝ=>L (F ((0:A),s•w)))=(fun s:ℝ=>colorCoeff
      (actualFramePathMatrix U (s•w) x (nativeSelectedFaceRoute μ ν)) c):=by
    funext s
    unfold F
    rw [rawTopNativeTwoStagePathMatrixExact432,actualOldPhysicalInsertedFieldZero432]
    rfl
  rw [he] at hscalar
  rw [hscalar.deriv]
  have hq(q:ActualOldDirectCol432 N):J (actualOldDirectFrameInput432 N q)=
      actualNativeCurvatureJet U x μ ν q.1 q.2 c:=by
    have hh:=actualOldNativeCurvatureJetTwoStageReentry432 N U x μ ν q c 0
    rw [actualOldPhysicalInsertedFieldZero432] at hh
    exact hh.symm
  have hw:w=∑q:ActualOldDirectCol432 N,w q•actualOldDirectFrameInput432 N q:=by
    funext y
    simp [actualOldDirectFrameInput432,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  calc
    J w=J (∑q:ActualOldDirectCol432 N,w q•actualOldDirectFrameInput432 N q):=congrArg J hw
    _=_:=by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [map_smul,hq,smul_eq_mul]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularFineDirectionalDerivative432
