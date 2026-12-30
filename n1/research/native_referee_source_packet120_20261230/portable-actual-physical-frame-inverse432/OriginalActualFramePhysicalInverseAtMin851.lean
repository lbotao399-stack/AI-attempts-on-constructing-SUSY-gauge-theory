import OriginalActualFrameWholeHessian851
import OriginalActualFrameProtectedCenter851
import Mathlib.Tactic

/-! The original globally minimizing protected frame itself is
in the same actual positive mean-zero chart. The exact completed
Hessian of its literal objective has the quantitative inverse
bound; no externally supplied local error or chart coordinates. -/
namespace XuGap.ActualFramePhysicalPair851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualFrameSqrtChart851
 ActualFrameHessianPrice851 ActualFrameRowMinimizer851 ActualRowColQuadratic851
 ActualPredictorTrueMean851
open scoped BigOperators Matrix
noncomputable section
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

def completedPhysicalFrame (W:I→I→J→SU2)(w:J→ℝ)(z:I→ZVec):Matrix (Slot I) (Slot I) ℝ:=
  meanP*((Fintype.card I:ℝ)•physicalFrameHessian W w z)*meanP+
    2•((1:Matrix (Slot I) (Slot I) ℝ)-meanP)

theorem actualPhysicalFrameInverseAtMin
    (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (rev:J≃J)(hWrev:∀i j o,W j i (rev o)=(W i j o)⁻¹)
    (hwrev:∀o,w (rev o)=w o)(hself:∀i o,W i i o=1)
    (h:I→SU2)(hmin:∀g,totalCost W w h≤totalCost W w g)
    (δ:ℝ)(hδ:0≤δ)(hsmall:69120*δ<1)(hW:∀i j o,chord (W i j o)≤δ):
    ∃(hn:siteMean h≠0)(z:I→ZVec)(hz:∀i,squareSum (z i)<1),
      (∀i,nativeChartGroup (z i) (hz i)=(normalizedGroup (siteMean h) hn)⁻¹*h i) ∧
      (∀i k,|z i k|≤18*δ) ∧ (∀k,∑i:I,z i k=0) ∧
      rowCap (completedPhysicalFrame W w z)⁻¹ ((2-138240*δ)⁻¹) ∧
      colCap (completedPhysicalFrame W w z)⁻¹ ((2-138240*δ)⁻¹):=by
  obtain ⟨hn,z,hz,hchart,hzcap,hmean⟩:=
    actualProtectedCenteredChart W w hw hs rev hWrev hwrev hself h hmin δ hδ (by linarith) hW
  refine ⟨hn,z,hz,hchart,hzcap,hmean,?_⟩
  have hW':∀i j o,chord (W i j o)≤18*δ:=fun i j o=>(hW i j o).trans (by linarith)
  have hi:=actualPhysicalFrameInverse W w z (18*δ) (by positivity)
    (by linarith) (by linarith) hW' hzcap hw hs
  unfold completedPhysicalFrame
  rw [actualProjectedFrameCompletion W w z hs]
  have he:7680*(18*δ)=138240*δ:=by ring
  rwa [he] at hi

end
end XuGap.ActualFramePhysicalPair851
#print axioms XuGap.ActualFramePhysicalPair851.actualPhysicalFrameInverseAtMin
