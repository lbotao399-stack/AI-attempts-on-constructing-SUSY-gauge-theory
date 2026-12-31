import TargetUniformOrder.Carrier

/-! Pointwise boundedness on two nested tails and the fixed-period hypothesis. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev ArrayForm (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  ℕ → ℕ → (TestSpace X →ₗ[ℂ] ℂ)

def PointBounds (A : ArrayForm X) (K : Set X) : Prop :=
  ∀ f ∈ testsOn K, ∃ C : ℝ, ∀ᶠ m in atTop, ∀ᶠ n in atTop, ‖A m n f‖ ≤ C

def FixedPeriod (A : ArrayForm X) (K : Set X) (s : Orders) (m : ℕ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ f ∈ testsOn K, ‖A m n f‖ ≤ B * gauge s f

def CommonOrder (A : ArrayForm X) (K : Set X) : Prop :=
  ∃ s : Orders, ∀ᶠ m in atTop, FixedPeriod A K s m

def UniformBound (A : ArrayForm X) (K : Set X) : Prop :=
  ∃ (C : ℝ) (s : Orders), ∀ᶠ m in atTop, ∀ᶠ n in atTop,
    ∀ f ∈ testsOn K, ‖A m n f‖ ≤ C * gauge s f

def Tail (A : ArrayForm X) (m : ℕ) (f : TestSpace X) (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ‖A m n f‖ ≤ C + ε

end
end TargetReconstruction.UniformOrder
