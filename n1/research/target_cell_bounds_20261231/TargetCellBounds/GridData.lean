import TargetCellBounds.TestShift
import TargetCellBounds.Torus

/-! A shift of the four wall systems on the same mesh, with strict containment of each closed support. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

variable {k : ℕ}

def brick (l u : Space) := {x : Space | ∀ μ, l μ ≤ x μ ∧ x μ ≤ u μ}

def chamber (M : ℕ) (h : ℝ) (j : Fin 4 → ZMod M) (q : Index) :=
  {x : Space | ∀ μ, (j μ).val*h + (M:ℝ)*h*q μ < x μ ∧
    x μ < (j μ).val*h + (M:ℝ)*h*(q μ+1)}

def Placed (M : ℕ) (h : ℝ) (j : Fin 4 → ZMod M)
    (q : Fin k → Index) (b : Factors k) : Prop :=
  ∀ i, tsupport (b i) ⊆ chamber M h j (q i)

def Fits (M : ℕ) (h : ℝ) (l u : Fin k → Space) : Prop :=
  ∀ μ : Fin 4, (∑ i, (u i μ - l i μ + h)) < (M:ℝ)*h

end
end TargetReconstruction.Cells
