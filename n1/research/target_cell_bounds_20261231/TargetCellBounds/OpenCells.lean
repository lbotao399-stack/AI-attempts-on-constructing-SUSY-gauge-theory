import TargetCellBounds.Torus

/-! If a mesh residue avoids the closed interval, the entire interval lies strictly inside a single cell. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

theorem contains_interval {s t x y : ℝ} (ht : 0 < t) (hxy : x ≤ y)
    (ha : ∀ z : ℤ, ¬ (x ≤ s + t*z ∧ s + t*z ≤ y)) :
    ∃ z : ℤ, s + t*z < x ∧ y < s + t*(z+1) := by
  let q : ℤ := ⌊(x-s)/t⌋
  have h₁ : (q:ℝ)*t ≤ x-s := (le_div_iff₀ ht).mp (Int.floor_le _)
  have h₂ : x-s < ((q:ℝ)+1)*t := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one _)
  refine ⟨q,?_,?_⟩
  · by_contra! h
    exact ha q ⟨h,by linarith⟩
  · by_contra! h
    apply ha (q+1)
    push_cast
    exact ⟨by linarith,h⟩

end
end TargetReconstruction.Cells
