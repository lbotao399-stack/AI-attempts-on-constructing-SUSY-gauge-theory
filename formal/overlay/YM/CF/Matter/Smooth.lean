import YM.CF.Matter.Rep
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The entries of the adjoint are smooth in the entries of the doublet -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.SU
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : WithTop ℕ∞} {f : X → Op F}

lemma each_smooth_at {x : X} (h : ∀ i j, ContDiffAt ℝ k (fun t => f t i j) x) (i j : Sheet) :
    ContDiffAt ℝ k (fun t => each (f t) i j) x := by
  have hr {g : X → ℂ} (h : ContDiffAt ℝ k g x) : ContDiffAt ℝ k (fun t => rt*g t) x :=
    contDiffAt_const.mul h
  fin_cases i <;> fin_cases j
  · exact (h 0 0).mul (h 0 0)
  · exact hr ((h 0 0).mul (h 0 1))
  · exact (h 0 1).mul (h 0 1)
  · exact hr ((h 0 0).mul (h 1 0))
  · exact ((h 0 0).mul (h 1 1)).add ((h 0 1).mul (h 1 0))
  · exact hr ((h 0 1).mul (h 1 1))
  · exact (h 1 0).mul (h 1 0)
  · exact hr ((h 1 0).mul (h 1 1))
  · exact (h 1 1).mul (h 1 1)

lemma each_smooth (h : ∀ i j, ContDiff ℝ k (fun t => f t i j)) (i j : Sheet) :
    ContDiff ℝ k (fun t => each (f t) i j) :=
  contDiff_iff_contDiffAt.mpr fun _ => each_smooth_at (fun i j => (h i j).contDiffAt) i j
end YM.CF.SU
