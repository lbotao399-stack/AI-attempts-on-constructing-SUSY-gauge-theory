import TargetUniformOrder.Forms

/-! Two countable bounds. The cutoff threshold may depend on the probe in the second bound. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def OnFamily (K : Set X) (e : ℕ → TestSpace X) : Prop :=
  (∀ i, e i ∈ testsOn K) ∧
    ∀ f ∈ testsOn K, ∀ s : Orders, ∀ ε : ℝ, 0 < ε → ∃ i, gauge s (f - e i) < ε

def ProbeBounds (A : ArrayForm X) (e : ℕ → TestSpace X) : Prop :=
  (∃ s : Orders, ∀ᶠ m in atTop, ∃ B : ℝ, 0 ≤ B ∧
    ∀ᶠ n in atTop, ∀ i, ‖A m n (e i)‖ ≤ B * gauge s (e i)) ∧
  (∃ (t : Orders) (C : ℝ), 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ i,
    ∀ᶠ n in atTop, ‖A m n (e i)‖ ≤ C * gauge t (e i))

def Close (A : ArrayForm X) (f : TestSpace X) (z : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop, ‖A m n f - z‖ < ε

def FiniteOrder (A : ArrayForm X) : Prop :=
  ∀ m n, ∃ (t : Orders) (C : ℝ), 0 ≤ C ∧ ∀ f, ‖A m n f‖ ≤ C * gauge t f

end
end TargetReconstruction.UniformOrder
