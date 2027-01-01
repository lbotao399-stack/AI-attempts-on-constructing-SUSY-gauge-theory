import ActualOldFramePathEntrySmooth432
import ActualOldFrameGradientGauge432
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Joint actual objective and partial physical log gradient in
same finite space, via one genuine derivative rather than a
separate arbitrary numerical gradient. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
local notation "A"=>ActualFrameInput n
local notation "Z"=>FrameVec I
local notation "E"=>A×Z

set_option maxHeartbeats 1000000 in
theorem actualOldFrameGradientJointRead432(U:Config n)(W:ActualFramePairRoutes n I J)
    (a:A)(z:Z)(p:FrameSlot I):
    actualFrameGradient U W a z p=
      fderiv ℝ (fun az:E=>actualFrameObjective U W az.1 az.2) (a,z) (0,Pi.single p 1):=by
  let P:Z→E:=fun z=> (a,z)
  let R:Z→L[ℝ]E:=(0:Z→L[ℝ]A).prod (ContinuousLinearMap.id ℝ Z)
  have hP:HasFDerivAt P R z:=by
    have h1:HasFDerivAt (fun _:Z=>a) (0:Z→L[ℝ]A) z:=hasFDerivAt_const _ _
    have h2:HasFDerivAt (fun z:Z=>z) (ContinuousLinearMap.id ℝ Z) z:=hasFDerivAt_id _
    exact h1.prodMk h2
  let F:=fun az:E=>actualFrameObjective U W az.1 az.2
  have hd:HasFDerivAt F (fderiv ℝ F (a,z)) (a,z):=
    ((actualOldFrameObjectiveSmooth432 U W).differentiable (by simp) (a,z)).hasFDerivAt
  have hc:HasFDerivAt (F ∘ P) ((fderiv ℝ F (a,z)).comp R) z:=hd.comp z hP
  exact congrArg (fun T:Z→L[ℝ]ℝ=>T (Pi.single p 1)) hc.fderiv

set_option maxHeartbeats 1000000 in
theorem actualOldFrameGradientJointSmooth432(U:Config n)(W:ActualFramePairRoutes n I J):
    ContDiff ℝ ⊤ (fun az:E=>actualFrameGradient U W az.1 az.2):=by
  apply contDiff_pi.mpr
  intro p
  let F:=fun az:E=>actualFrameObjective U W az.1 az.2
  have hF:ContDiff ℝ ⊤ F:=actualOldFrameObjectiveSmooth432 U W
  have hf:ContDiff ℝ ⊤ (fun az:E=>fderiv ℝ F az):=hF.fderiv_right (by simp)
  have hc:ContDiff ℝ ⊤ (fun _:E=>((0,Pi.single p (1:ℝ)):E)):=contDiff_const
  have ha:=hf.clm_apply hc
  convert ha using 1
  funext az
  exact actualOldFrameGradientJointRead432 U W az.1 az.2 p

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFrameGradientJointSmooth432
