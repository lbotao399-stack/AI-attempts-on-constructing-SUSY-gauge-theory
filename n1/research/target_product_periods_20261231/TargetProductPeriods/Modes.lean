import TargetProductPeriods.RowLimits

/-! Simultaneous control of both limits. Only the inner constant can depend on the row. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {E : Type} [NormedAddCommGroup E]
  {F H : ℕ → ℕ → E → ℂ} {g h : E → ℂ}

structure Modes (F : ℕ → ℕ → E → ℂ) (g : E → ℂ) : Prop where
  convergence : ∀ ξ, Tendsto (fun m => capLimit (fun n => F m n ξ)) atTop (𝓝 (g ξ))
  bound : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ᶠ m in atTop,
    ∀ ξ, Disk (fun n => F m n ξ) (C * weight q ξ)
  rows : ∃ p : ℕ, ∀ᶠ m in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
    ∀ ξ, ‖F m n ξ‖ ≤ B * weight p ξ

theorem zero_modes : Modes (fun _ _ _ => (0 : ℂ)) (fun _ : E => 0) := by
  have he : capLimit (fun _ : ℕ => (0 : ℂ)) = 0 :=
    (show Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0) from tendsto_const_nhds).limUnder_eq
  refine ⟨fun ξ => ?_,⟨0,0,le_rfl,Eventually.of_forall (fun _ _ =>
    ⟨0,tendsto_const_nhds,by simp⟩)⟩,0,Eventually.of_forall (fun _ =>
      ⟨0,le_rfl,Eventually.of_forall (fun _ _ => by simp)⟩)⟩
  simp only [he]
  exact tendsto_const_nhds

end
end TargetReconstruction.UniformOrder
