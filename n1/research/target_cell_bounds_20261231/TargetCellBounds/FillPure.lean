import TargetCellBounds.FillData
import TargetCellBounds.WordPrice

/-! A homogeneous fill from an empty cell costs exactly one. A nonempty cell pays for all its slots. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}

variable {k : ℕ} {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ}
  {N : (Index → X) → ℂ} {D s : ℂ} {tag : X → Cell H}


theorem Fills.pure (h : Fills p b C E tag N D s) (hc : 0 ≤ C) (hb : ∀ i, 0 ≤ b i) :
    PureEstimate H (hasTag tag) (fun a => ‖N a / D‖)
      (fun x => localCost (E*C) p b (tag x)) := by
  rintro a ha ⟨i,hi⟩
  change ∀ n, tag (a n) = i at hi
  change ‖N a / D‖ ≤ price H (fun x => localCost (E*C) p b (tag x)) a
  rw [pure_price (a := a) (w := fun x => localCost (E*C) p b (tag x)) H (r := localCost (E*C) p b i) (fun n => congrArg _ (hi n))]
  by_cases ho : i ∈ occupied p
  · have hv := h.lower
    have hf := h.filled a ha i hi ho
    rw [norm_mul] at hf hv
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr h.vacuum),mul_comm,localCost,if_pos ho]
    exact root_scale (norm_pos_iff.mpr h.scale) hc (Finset.prod_nonneg fun j _ => hb j) hf hv
  rw [h.empty a ha i hi ho,div_self h.vacuum,norm_one,unoccupied_cost _ _ ho,one_pow]

end
end TargetReconstruction.Cells
