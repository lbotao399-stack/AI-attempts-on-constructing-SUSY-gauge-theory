import TargetCellBounds.FillBound

/-! The datum of one canonical fill at one regulator, with the positions of all slots on the same board. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}

variable {k : ℕ} {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ}
  {N : (Index → X) → ℂ} {D s : ℂ} {tag : X → Cell H}


structure Realization (b : Fin k → ℝ) (C E : ℝ) (z : ℂ) where
  half : ℕ
  [positive : NeZero half]
  X : Type
  [finite : Finite X]
  tag : X → Cell half
  slot : Fin k → Cell half
  rho : Fin 4 → X → X
  N : (Index → X) → ℂ
  D : ℂ
  scale : ℂ
  a : Index → X
  fill : Fills slot b C E tag N D scale
  form : PositivePairs half (hasTag tag) rho (fun u => N u / D)
  periodic : Tiling half (hasTag tag) a
  layout : ∀ i, tag (a (rep i)) = i
  reading : ‖z‖ = ‖N a / D‖

theorem Realization.bound {z : ℂ} (A : Realization b C E z) (hc : 0 ≤ C)
    (hr : 1 ≤ E*C) (hb : ∀ i, 0 ≤ b i) : ‖z‖ ≤ (E*C)^k * ∏ i, b i := by
  letI := A.positive
  letI := A.finite
  rw [A.reading]
  exact uniform_word A.fill A.form A.periodic A.layout hc hr hb

end
end TargetReconstruction.Cells
