import TargetReconstruction.BoundaryValues.Tensor
import TargetUniformOrder.Read

/-! Compact ordered rectangles and products of one-position test functions. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

abbrev Factors (k : ℕ) := Fin k → TestSpace Space
abbrev Box (k : ℕ) := Fin k → Set Space

variable {k : ℕ}

def rectangle (D : Box k) : Set (Sites k) := univ.pi D

structure Separated (D : Box k) : Prop where
  compact : ∀ i, IsCompact (D i)
  ordered : rectangle D ⊆ TargetReconstruction.ordered k

def InBox (u : Factors k) (D : Box k) : Prop :=
  ∀ i, u i ∈ testsOn (D i)

def Cuts (u : Factors k) : Prop := ∃ D, Separated D ∧ InBox u D

theorem InBox.ordered {u : Factors k} {D : Box k} (hu : InBox u D)
    (h : Separated D) : TimeOrdered (Boundary.tensor u) := by
  have hK : IsCompact (rectangle D) := isCompact_univ_pi h.compact
  apply timeOrdered_of_subset hK h.ordered
  refine closure_minimal ?_ hK.isClosed
  intro y hy i _
  by_contra hi
  have hz : u i (y i) = 0 := (outside (h.compact i).isClosed _).mp (hu i) _ hi
  apply hy
  rw [Boundary.tensor_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hz

theorem Cuts.time {u : Factors k} (hu : Cuts u) : TimeOrdered (Boundary.tensor u) := by
  obtain ⟨_,h,hu⟩ := hu
  exact hu.ordered h

end
end TargetReconstruction.UniformOrder
