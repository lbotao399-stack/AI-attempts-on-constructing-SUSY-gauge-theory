import XuGap.BandSlope
import Mathlib.Analysis.Distribution.SchwartzSpace
noncomputable section
open Filter Topology Set
open scoped SchwartzMap
namespace XuGap
theorem actualTestTranslate_growth (v : Momentum) :
    (fun x : Momentum => x-v).HasTemperateGrowth := by
  have hder : fderiv ℝ (fun x : Momentum => x-v) = fun _ => ContinuousLinearMap.id ℝ Momentum := by
    funext x
    exact ((hasFDerivAt_id x).sub_const v).fderiv
  apply Function.HasTemperateGrowth.of_fderiv (f:=fun x : Momentum => x-v) (h'f:=by rw [hder]; exact Function.HasTemperateGrowth.const _)
    (differentiable_id.sub_const _) (k:=1) (C:=1+‖v‖)
  intro x
  have h := norm_sub_le x v
  exact h.trans (by simp only [pow_one]; nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg v)])

def actualTestShift (v : Momentum) : 𝓢(Momentum,ℂ) →L[ℂ] 𝓢(Momentum,ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (actualTestTranslate_growth v) (show AntilipschitzWith 1 (fun x : Momentum => x-v) from
    (show Isometry (fun x : Momentum => x-v) from isometry_iff_dist_eq.2 (fun x y => by rw [dist_sub_right])).antilipschitz)

theorem actualTestShift_apply (v : Momentum) (f : 𝓢(Momentum,ℂ)) (x : Momentum) :
    actualTestShift v f x=f (x-v) := rfl
theorem actualTestShift_add (v w : Momentum) (f : 𝓢(Momentum,ℂ)) :
    actualTestShift v (actualTestShift w f)=actualTestShift (v+w) f := by
  ext x
  simp only [actualTestShift_apply]
  congr 1
  abel

theorem actualTestShift_support (v : Momentum) (f : 𝓢(Momentum,ℂ)) :
    Function.support ⇑(actualTestShift v f) = (fun x => v+x) '' Function.support ⇑f := by
  ext x
  constructor
  · intro hx
    refine ⟨x-v,?_,by change v+(x-v)=x; rw [add_comm,sub_add_cancel]⟩
    change f (x-v)≠0
    change actualTestShift v f x≠0 at hx
    rwa [actualTestShift_apply] at hx
  · rintro ⟨y,hy,rfl⟩
    change actualTestShift v f (v+y)≠0
    rw [actualTestShift_apply,show v+y-v=y by abel]
    exact hy
#print axioms XuGap.actualTestTranslate_growth
#print axioms XuGap.actualTestShift_apply
#print axioms XuGap.actualTestShift_add
#print axioms XuGap.actualTestShift_support
end XuGap
