import TargetCellBounds.Canonical

/-! For a given compact support the same mesh origin and slot assignment work for every word at that cutoff. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {P : UniformOrder.Path c N a β Z} {D : Box k}

variable {R : ℕ → Regulator} {b : ℝ} {s : Fin k → Orders} {C E : ℝ}

def CanPlace (b : ℝ) (D : Box k) : Prop :=
  ∀ (R : ℕ → Regulator) (g : Grid R b), ∀ᶠ n in atTop, Placeable (g.m n) (g.h n) D

theorem can_place (hD : ∀ i, IsCompact (D i)) : ∃ b : ℝ, 0 < b ∧ CanPlace b D := by
  obtain ⟨b,hb,h⟩ := placement_threshold hD
  exact ⟨b,hb,fun _ g => h _ g.width g.h g.m g.positive g.many g.shrinking g.side⟩

theorem CanonicalRow.control (h : CanonicalRow R c l D s C E b) (hp : CanPlace b D)
    (hc : 0 ≤ C) (hr : 1 ≤ E*C) (u : Factors k) (hu : InBox u D) {z : ℂ}
    (hz : Tendsto (fun n => physicalWord (R n) c l (fun i => u i)) atTop (𝓝 z)) :
    ‖z‖ ≤ (E*C)^k * ∏ i, jets (s i) (u i) := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨A,hA,he⟩ := hg u hu
  refine compare_fills (C := C) (E := E) (A := A) hc hr (fun _ => jets_nonneg _ _) ?_ hz he
  filter_upwards [hp R g,hA] with n hn ht
  obtain ⟨j,q,hq⟩ := hn
  obtain ⟨r,_⟩ := ht j q (hq u hu)
  exact ⟨r⟩

end
end TargetReconstruction.Cells
