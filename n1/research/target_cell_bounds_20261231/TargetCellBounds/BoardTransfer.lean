import TargetCellBounds.BoardPacket

/-! Pass uniform estimates from the canonical fills to the physical reading only after their values agree in the limit. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}

variable {k : ℕ} {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ}
  {N : (Index → X) → ℂ} {D s : ℂ} {tag : X → Cell H}

theorem limit_of_fills {z : ℂ} {A : ℕ → ℂ} (hc : 0 ≤ C) (hr : 1 ≤ E*C)
    (hb : ∀ i, 0 ≤ b i) (H : ∀ᶠ n in atTop, Nonempty (Realization b C E (A n)))
    (hz : Tendsto A atTop (𝓝 z)) : ‖z‖ ≤ (E*C)^k * ∏ i, b i := by
  refine le_of_tendsto hz.norm ?_
  filter_upwards [H] with n hn
  exact hn.some.bound hc hr hb

theorem compare_fills {z : ℂ} {A B : ℕ → ℂ} (hc : 0 ≤ C) (hr : 1 ≤ E*C)
    (hb : ∀ i, 0 ≤ b i) (H : ∀ᶠ n in atTop, Nonempty (Realization b C E (A n)))
    (hz : Tendsto B atTop (𝓝 z)) (he : Tendsto (fun n => A n - B n) atTop (𝓝 0)) :
    ‖z‖ ≤ (E*C)^k * ∏ i, b i := by
  apply limit_of_fills hc hr hb H
  simpa using he.add hz

end
end TargetReconstruction.Cells
