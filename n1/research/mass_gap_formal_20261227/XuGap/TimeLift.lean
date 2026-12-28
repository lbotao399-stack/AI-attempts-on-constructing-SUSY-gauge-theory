import XuGap.TimePrimitive

/-!
# A compact time primitive gives only a temporal derivative in four dimensions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
variable {h : ℝ → ℝ} {r R : ℝ}


def timeLift (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) : HookFn :=
  ⟨fun x => h (timePart x),hh.comp timePart.contDiff⟩

theorem timeLift_derivative (hh : ContDiff ℝ ∞ h) (i : HookIdx) (x : Momentum) :
    (hookD i (timeLift h hh)).val x =
      if i = 0 then deriv h (timePart x) else 0 := by
  change fderiv ℝ (h ∘ timePart) x (hookUnit i) = _
  rw [fderiv_comp x (hh.differentiable (by simp) _)
    (timePart.differentiable x),timePart.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ h (timePart x) (hookUnit i 0) = _
  by_cases hi : i = 0
  · subst i
    rw [if_pos rfl,show hookUnit 0 0 = 1 by simp [hookUnit,EuclideanSpace.single_apply]]
    rfl
  simp [hookUnit,EuclideanSpace.single_apply,hi,Ne.symm hi]

theorem timeLift_compact_derivative (hh : ContDiff ℝ ∞ h)
    (hs : ∀ s, R < |s| → h s = 0) (hm : (∫ s, h s) = 0) :
    ∃ w : HookFn, InStrip R w ∧ (∀ i, i ≠ 0 → hookD i w = 0) ∧
      ∀ x, (hookD 0 w).val x = h (timePart x) := by
  refine ⟨timeLift _ (timePrimitive_smooth hh R),fun x hx =>
    timePrimitive_vanish hs hm _ hx,?_,?_⟩
  · intro i hi
    ext x
    rw [timeLift_derivative,if_neg hi]
    rfl
  · intro x
    rw [timeLift_derivative,if_pos rfl,(timePrimitive_deriv hh R _).deriv]

#print axioms XuGap.timeLift_derivative
#print axioms XuGap.timeLift_compact_derivative

end XuGap
