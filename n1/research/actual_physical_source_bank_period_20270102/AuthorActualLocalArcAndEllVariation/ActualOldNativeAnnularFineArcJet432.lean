import Step05ActualNativeInsertedPathUniformOrder432
import ActualOldNativeScalarLineJetShift432
import ActualOldNativeSameDirectionInsertionAdd432
import ActualOldNativeAnnularFineDirectionalDerivative432
import ActualOldNativeAnnularTaylorFromActualC2Jet432
/-! Genuine four-edge stored face word on the actual fine insertion
arc. A local full second derivative bound at EVERY inserted base,
before period and L (four occurrences), is transferred to the same
real interval. This is a Taylor source, not an endpoint comparison
of independent fields. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompatiblePair851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff
noncomputable section
variable {n:ℕ}[NeZero n]
theorem actualOldNativeAnnularFramePathGroup432(U:Config n)(w:ActualFrameInput n)
    (x:Site n)(p:List Step):
    actualFramePathMatrix U w x p=fundamental (signedTransport
      (actualOldPhysicalInsertedField432 U w) x p):=by
  rw [←rawTopNativeInsertedPathMatrixExact432,rawTopNativeInsertedWordMatrixGroup432,
    rawTopNativeInsertedPathGroupRead432]

theorem actualOldNativeAnnularFineArcJet432:
    ∃D:ℝ,1≤D∧∀(N:ℕ+)[NeZero N.val],∀(U:Config N.val)(w:ActualFrameInput N.val)
      (x:Site N.val)(μ ν:Fin 4)(c:Fin 3),
      let f:=fun s:ℝ=>colorCoeff (actualFramePathMatrix U (s•w) x
        (nativeSelectedFaceRoute μ ν)) c
      ∀s∈Set.Icc (0:ℝ) 1,ContDiffAt ℝ 2 f s∧
        |iteratedDeriv 2 f s|≤‖rawTopColorCoeffCLM432 c‖*(4*D)^2*‖w‖^2:=by
  obtain ⟨D,hD,hJ⟩:=rawTopNativeInsertedWordUniformOrder432 2
  refine ⟨D,hD,?_⟩
  intro N _ U w x μ ν c f s hs
  let V:=actualOldPhysicalInsertedField432 U (s•w)
  let p:=nativeSelectedFaceRoute μ ν
  let g:=rawTopNativeInsertedWordMatrix432 V (rawTopNativePathDescriptors432 x p)
  let L:=rawTopColorCoeffCLM432 c
  have hg:ContDiffAt ℝ 2 g 0:=(rawTopNativeInsertedWordSmooth432 V _).contDiffAt.of_le (by simp)
  have hG:‖iteratedFDeriv ℝ 2 g 0‖≤(4*D)^2:=by
    have h:=hJ N.val V (rawTopNativePathDescriptors432 x p) 0 (by simp) 2 le_rfl
    rw [rawTopNativePathDescriptorLength432] at h
    have hp:p.length=4:=by simp [p,nativeSelectedFaceRoute]
    rw [hp] at h
    exact h
  have hloc:=actualOldNativeScalarLineJetBound432 g L w ((4*D)^2) (sq_nonneg _) hg hG
  let F:=fun u:ℝ=>L (g (u•w))
  have he(u:ℝ):F u=f (u+s):=by
    unfold F g L f V
    change colorCoeff (rawTopNativeInsertedWordMatrix432
      (actualOldPhysicalInsertedField432 U (s•w))
      (rawTopNativePathDescriptors432 x p) (u•w)) c=colorCoeff
        (actualFramePathMatrix U ((u+s)•w) x p) c
    rw [rawTopNativeInsertedPathMatrixExact432,actualOldNativeAnnularFramePathGroup432,
      actualOldNativeAnnularFramePathGroup432,actualOldNativeSameDirectionInsertionAdd432]
  exact actualOldNativeScalarLineJetShift432 f F s (‖L‖*(4*D)^2*‖w‖^2) he hloc.1 hloc.2

theorem actualOldNativeAnnularFineArcTaylor432:
    ∃D:ℝ,1≤D∧∀(N:ℕ+)[NeZero N.val],∀(U:Config N.val)(w:ActualFrameInput N.val)
      (x:Site N.val)(μ ν:Fin 4)(c:Fin 3),
      let f:=fun s:ℝ=>colorCoeff (actualFramePathMatrix U (s•w) x
        (nativeSelectedFaceRoute μ ν)) c
      |f 1-f 0-(∑q:ActualOldDirectCol432 N,w q*actualNativeCurvatureJet U x μ ν q.1 q.2 c)|≤
        ‖rawTopColorCoeffCLM432 c‖*(4*D)^2*‖w‖^2:=by
  obtain ⟨D,hD,hJ⟩:=actualOldNativeAnnularFineArcJet432
  refine ⟨D,hD,?_⟩
  intro N _ U w x μ ν c f
  have h:=actualOldNativeScalarTaylorFromC2Jet432 f
    (‖rawTopColorCoeffCLM432 c‖*(4*D)^2*‖w‖^2) (by positivity)
    (hJ N U w x μ ν c)
  have he:deriv f 0=∑q:ActualOldDirectCol432 N,w q*actualNativeCurvatureJet U x μ ν q.1 q.2 c:=
    actualOldNativeAnnularFineDirectionalDerivative432 N U x μ ν c w
  rwa [he] at h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularFramePathGroup432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularFineArcJet432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularFineArcTaylor432
