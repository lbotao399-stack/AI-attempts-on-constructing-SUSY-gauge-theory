import XuGap.ActualCompactSmearRegular
import XuGap.ActualUniformSeminorm
import XuGap.ActualOriginalLocalLinearWard
noncomputable section
open Set
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (X:ContinuumFields S.resolution ι)
theorem actualLocalRow_regular {O:Set Momentum} {p:Bool} {A:Module.End ℂ S.resolution.smooth}
    (hA:A∈actualLocalLinearRow X O p):ActualSeminormRegular S A:=by
  classical
  induction hA using Submodule.span_induction with
  | mem A h =>
    obtain ⟨i,f,hf,_,_,rfl⟩:=h
    exact actualCompactSmear_regular X i f hf
  | zero => exact fun m=>⟨m,0,le_rfl,fun v=>by simp⟩
  | add A B _ _ hA hB =>
    exact ActualUniformSeminormRegular.each S (ActualUniformSeminormRegular.add S
      (ActualUniformSeminormRegular.constant (α:=Unit) S A hA)
      (ActualUniformSeminormRegular.constant (α:=Unit) S B hB)) ()
  | smul c A _ hA =>
    exact ActualUniformSeminormRegular.each S (ActualUniformSeminormRegular.smul S
      (ActualUniformSeminormRegular.constant (α:=Unit) S A hA) c) ()
#print axioms XuGap.actualLocalRow_regular
end XuGap
