import XuGap.ContinuumDomain
import XuGap.ActualLocalBox
noncomputable section
open Set Metric
open scoped SchwartzMap ComplexConjugate
namespace XuGap
def actualConjugateSpaceTest (f:SpaceTest) : SpaceTest where
  toFun:=Complex.conjLIE ∘ f
  smooth':=Complex.conjCLE.toContinuousLinearMap.contDiff.comp f.smooth'
  decay' k n:=by
    obtain ⟨C,hC⟩:=f.decay' k n
    refine ⟨C,fun x=>?_⟩
    rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left (⇑f) x n]
    exact hC x
theorem actualConjugateSpaceTest_apply (f:SpaceTest) (x:Momentum) :
    actualConjugateSpaceTest f x=star (f x) := by rfl
theorem actualConjugateSpaceTest_support (f:SpaceTest) :
    Function.support ⇑(actualConjugateSpaceTest f)=Function.support ⇑f := by
  ext x
  simp [Function.mem_support,actualConjugateSpaceTest_apply]
theorem actualConjugateSpaceTest_tsupport (f:SpaceTest) :
    tsupport ⇑(actualConjugateSpaceTest f)=tsupport ⇑f := by
  unfold tsupport
  rw [actualConjugateSpaceTest_support]
theorem actualDiamond_support (η:ℝ) (hη:η≤1) (f:SpaceTest)
    (hf:tsupport ⇑f⊆{x:Momentum | |actualTimeProjection x|+‖actualSpaceProjection x‖<η}) :
    HasCompactSupport (⇑f:Momentum→ℂ) ∧ tsupport ⇑f⊆closedBall 0 4 := by
  have hB : tsupport ⇑f⊆closedBall 0 4 := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact (actualCoordinate_norm x).trans ((hf hx).le.trans (hη.trans (by norm_num)))
  exact ⟨(isCompact_closedBall (0:Momentum) 4).of_isClosed_subset isClosed_closure hB,hB⟩
#print axioms XuGap.actualConjugateSpaceTest
#print axioms XuGap.actualConjugateSpaceTest_apply
#print axioms XuGap.actualConjugateSpaceTest_support
#print axioms XuGap.actualConjugateSpaceTest_tsupport
#print axioms XuGap.actualDiamond_support
end XuGap
