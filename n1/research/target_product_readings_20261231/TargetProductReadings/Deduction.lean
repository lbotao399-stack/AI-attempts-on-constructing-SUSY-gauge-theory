import TargetProductReadings.Oscillations
import TargetProductReadings.FiniteSpan
import TargetProductReadings.Subtract

/-! A product basis of controlled tests supplies controlled joint cutoffs. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}

theorem windows_of_control {o : Ops V} (E : Euclidean o G)
    (H : ∀ k (l : Fin k → Paper.Field) (b : Factors k), Cuts b →
      Controlled G j c R l (Boundary.tensor b)) : HasWindows G j c R := by
  intro k l K hK ho
  obtain ⟨s,hs,hcov⟩ := patches hK ho
  obtain ⟨a,ha,h1⟩ := join_patches s hs
  refine ⟨a,?_,fun y hy => h1 y (hcov y hy)⟩
  clear h1
  induction ha with
  | zero => exact zero_controlled
  | atom u hu => exact H k l u hu
  | sub _ _ h₁ h₂ => exact Controlled.sub E h₁ h₂

end
end TargetReconstruction.UniformOrder
