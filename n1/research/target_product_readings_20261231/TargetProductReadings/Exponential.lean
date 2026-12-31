import TargetUniformOrder.Modes

/-! All derivative orders of an exponential of a real-linear map to the complex numbers. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem exp_jet (L : X →L[ℝ] ℂ) (x : X) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => Complex.exp (L y)) x‖ ≤ ‖L‖^n * ‖Complex.exp (L x)‖ := by
  let g := fun y => Complex.exp (L y)
  have hg : ContDiff ℝ ∞ g := L.contDiff.cexp
  let T : ℂ →L[ℝ] (X →L[ℝ] ℂ) :=
    (ContinuousLinearMap.toSpanSingleton ℂ L).restrictScalars ℝ
  have ht : ‖T‖ = ‖L‖ := by
    change ‖ContinuousLinearMap.toSpanSingleton ℂ L‖ = ‖L‖
    rw [ContinuousLinearMap.norm_toSpanSingleton]
  have e : fderiv ℝ g = T ∘ g := by
    funext y
    exact (L.hasFDerivAt.cexp).fderiv
  change ‖iteratedFDeriv ℝ n g x‖ ≤ _
  induction n with
  | zero => simp [norm_iteratedFDeriv_zero,g]
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv,e]
    refine (T.norm_iteratedFDeriv_comp_left (hg.contDiffAt (x := x))
      (n := n) (by exact_mod_cast le_top)).trans ?_
    rw [ht,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)

end
end TargetReconstruction.UniformOrder
