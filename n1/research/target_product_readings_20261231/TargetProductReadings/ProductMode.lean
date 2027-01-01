import TargetProductReadings.Responses
import TargetProductReadings.ModulatedProduct

/-! The regulated and continuum tests of a single frequency are exactly the original tensor readings. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}

variable {D : Box k} {b : Factors k}

theorem observed_tensor (h : Separated D) (hb : InBox b D)
    (n : ℕ) (ξ : Frequency k) :
    observed R c l (Boundary.tensor b) n ξ =
      (R n).form c l (Boundary.tensor (modulated h hb ξ)) := by
  rw [Regulator.literal]
  have he : (Boundary.tensor (modulated h hb ξ) : Sites k → ℂ) =
      fun y => Boundary.tensor b y * wave ((chart (Sites k)).symm y) ξ :=
    funext (modulated_eq h hb ξ)
  rw [he]
  rfl

theorem answer_tensor (h : Separated D) (hb : InBox b D) (ξ : Frequency k) :
    answer G j l (Boundary.tensor b) ξ =
      target G j l (Boundary.tensor (modulated h hb ξ)) := by
  unfold answer continuum target density
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [modulated_eq]
  ring

theorem ProductTests.frequency (p : ProductTests G j c R) (l : Fin k → Paper.Field)
    (h : Separated D) (hb : InBox b D) (ξ : Frequency k) :
    Tendsto (fun n => observed R c l (Boundary.tensor b) n ξ) atTop
      (𝓝 (answer G j l (Boundary.tensor b) ξ)) := by
  simp only [observed_tensor h hb,answer_tensor h hb]
  exact p k l _ ⟨D,h,modulated_box h hb ξ⟩

end
end TargetReconstruction.UniformOrder
