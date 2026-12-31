import TargetCellBounds.BoardTransfer

/-! Use a single slot assignment at each physical scale, with constants fixed before the scale is chosen. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}

variable {k : ℕ} {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ}
  {N : (Index → X) → ℂ} {D s : ℂ} {tag : X → Cell H}


def Certified (H : ℕ) (p : Fin k → Cell H) (b : Fin k → ℝ)
    (C E : ℝ) (z : ℂ) : Prop :=
  ∃ A : Realization b C E z, ∃ e : A.half = H, ∀ i,
    e ▸ A.slot i = p i

theorem Certified.bound {z : ℂ} (h : Certified H p b C E z) (hc : 0 ≤ C)
    (hr : 1 ≤ E*C) (hb : ∀ i, 0 ≤ b i) :
    ‖z‖ ≤ (E*C)^(occupied p).card * ∏ i, b i := by
  obtain ⟨A,e,hp⟩ := h
  subst H
  change ∀ i, A.slot i = p i at hp
  rw [← funext hp,A.reading]
  letI := A.finite
  exact filled_word A.fill A.form A.periodic A.layout hc hr hb

end
end TargetReconstruction.Cells
