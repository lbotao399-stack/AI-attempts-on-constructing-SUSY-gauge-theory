import TargetCellBounds.Bills
import TargetCellBounds.PureVacuum
import TargetCellBounds.ReflectPositive

/-! Record the bounds on homogeneous fills only, keeping the vacuum and the compensation fixed. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}

variable {k : ℕ} {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ}
  {N : (Index → X) → ℂ} {D s : ℂ} {tag : X → Cell H}

def hasTag (tag : X → Cell H) (i : Cell H) (x : X) : Prop := tag x = i

structure Fills (p : Fin k → Cell H) (b : Fin k → ℝ) (C E : ℝ)
    (tag : X → Cell H) (N : (Index → X) → ℂ) (D s : ℂ) : Prop where
  vacuum : D ≠ 0
  scale : s ≠ 0
  lower : 1 ≤ E^((2*H)^4) * ‖s*D‖
  empty : ∀ a, Tiling H (hasTag tag) a → ∀ i, (∀ n, tag (a n) = i) →
    i ∉ occupied p → N a = D
  filled : ∀ a, Tiling H (hasTag tag) a → ∀ i, (∀ n, tag (a n) = i) →
    i ∈ occupied p → ‖s*N a‖ ≤ (C * ∏ j ∈ Finset.univ with p j = i, b j)^((2*H)^4)

omit [NeZero H] in
theorem unoccupied_cost (R : ℝ) (b : Fin k → ℝ) {i : Cell H} (hi : i ∉ occupied p) :
    localCost R p b i = 1 := by
  have he : (Finset.univ.filter fun j => p j = i) = ∅ := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    exact fun h => hi (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,h⟩)
  simp [localCost,he,hi]

end
end TargetReconstruction.Cells
