import ActualOldFrameGradientJointSmooth432
import ActualOldFrameYGauge432
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Actual completed finite Y is smooth with both original input
and log-frame coordinates, no generic derivative receipt needed
for fixed U and same actual W. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
local notation "E"=>ActualFrameInput n×FrameVec I

set_option maxHeartbeats 1200000 in
theorem actualOldFrameYComponentSmooth432(U:Config n)(W:ActualFramePairRoutes n I J)(p:FrameSlot I):
    ContDiff ℝ ⊤ (fun az:E=>actualFrameY U W az.1 az.2 p):=by
  have hp:ContDiff ℝ ⊤ (fun az:E=>frameP *ᵥ az.2):=by
    apply contDiff_pi.mpr
    intro q
    simp only [Matrix.mulVec,dotProduct]
    apply ContDiff.sum
    intro j _
    exact ContDiff.mul contDiff_const (by fun_prop)
  have hG:ContDiff ℝ ⊤ (fun az:E=>actualFrameGradient U W az.1 (frameP *ᵥ az.2)):=
    by
      have hh:ContDiff ℝ ⊤ (fun az:E=>(az.1,frameP *ᵥ az.2)):=contDiff_fst.prodMk hp
      exact (actualOldFrameGradientJointSmooth432 U W).comp hh
  have h1:ContDiff ℝ ⊤ (fun az:E=>(frameP *ᵥ actualFrameGradient U W az.1 (frameP *ᵥ az.2)) p):=by
    simp only [Matrix.mulVec,dotProduct]
    apply ContDiff.sum
    intro j _
    exact ContDiff.mul contDiff_const (contDiff_pi.mp hG j)
  have h2:ContDiff ℝ ⊤ (fun az:E=>((1-frameP) *ᵥ az.2) p):=by
    simp only [Matrix.mulVec,dotProduct]
    apply ContDiff.sum
    intro j _
    exact ContDiff.mul contDiff_const (by fun_prop)
  simpa [actualFrameY,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using
    (ContDiff.mul (contDiff_const (c:=(Fintype.card I:ℝ))) h1).add h2

theorem actualOldFrameYSmooth432(U:Config n)(W:ActualFramePairRoutes n I J):
    ContDiff ℝ ⊤ (fun az:E=>actualFrameY U W az.1 az.2):=
  contDiff_pi.mpr (actualOldFrameYComponentSmooth432 U W)

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFrameYSmooth432
