import XuGap.ActualTimeMollifiedProfile
import XuGap.ActualCompactAdjointRow
noncomputable section
open Set Metric
open scoped SchwartzMap ComplexConjugate
namespace XuGap
def actualConjugateTimeTest (f:TimeTest):TimeTest:=
  SchwartzMap.bilinLeftCLM ((ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap)
    (Function.HasTemperateGrowth.const (E:=ℝ) (1:ℂ)) f
theorem actualConjugateTimeTest_apply (f:TimeTest) (t:ℝ):actualConjugateTimeTest f t=conj (f t):=by
  change conj (f t)*(1:ℂ)=_
  exact mul_one _
theorem actualConjugateTimeTest_support (f:TimeTest):
    Function.support ⇑(actualConjugateTimeTest f)=Function.support ⇑f:=by
  ext t
  change (actualConjugateTimeTest f t≠0)↔f t≠0
  simp [actualConjugateTimeTest_apply]
theorem actualTimeMollifiedProfile_conjugate (n:ℕ) (f:TimeTest) {r:ℝ}
    (hf:Function.support ⇑f⊆closedBall (0:ℝ) r) (y:Spatial):
    actualCompConjugated (actualTimeMollifiedProfile n f hf y)=
      actualTimeMollifiedProfile n (actualConjugateTimeTest f)
        (by rw [actualConjugateTimeTest_support];exact hf) y:=by
  ext x
  obtain ⟨p,rfl⟩:=actualTimeSpatialEquiv.symm.surjective x
  rcases p with ⟨t,z⟩
  rw [show actualTimeSpatialEquiv.symm (t,z)=jointVector (t,z) from rfl,actualJointVector_time_space]
  rw [show t • axis 0+spaceVector z=t • axis 0+spaceVector (y+(z-y)) by congr 2;abel]
  rw [actualCompConjugated_apply,actualTimeMollifiedProfile_value,actualTimeMollifiedProfile_value,
    actualConjugateTimeTest_apply]
  simp only [Complex.real_smul,map_mul,Complex.conj_ofReal]
#print axioms XuGap.actualConjugateTimeTest_apply
#print axioms XuGap.actualConjugateTimeTest_support
#print axioms XuGap.actualTimeMollifiedProfile_conjugate
end XuGap
