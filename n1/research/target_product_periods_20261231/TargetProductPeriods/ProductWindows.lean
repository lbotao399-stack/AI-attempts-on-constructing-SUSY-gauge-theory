import TargetProductPeriods.TestModeSub
import TargetProductPeriods.TestWindow

/-! Construct a plateau on a compact ordered set by finite combinations of products. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

theorem product_windows {o : Ops V} (E : Euclidean o G)
    (H : ProductEstimates c N a β Z) (P : ProductLimits G j c N a β Z) :
    WindowReads G j c N a β Z := by
  apply HasTestModes.windows
  intro k l K hK hO
  obtain ⟨s,hs,hcov⟩ := patches hK hO
  obtain ⟨b,hb,h1⟩ := join_patches s hs
  refine ⟨b,?_,fun y hy => h1 y (hcov y hy)⟩
  clear h1
  induction hb with
  | zero => exact zero_test_modes
  | atom u hu => exact atom_modes P H hu
  | sub _ _ h₁ h₂ => exact TestModes.sub E h₁ h₂

end
end TargetReconstruction.UniformOrder
