import LatticeGap.Nodes

/-! Three of the five clauses of `LabelSpaces` follow from the tie. `der_dim` and `star_dim` do not. -/

open GoT LatticeGap
namespace LatticeMap
theorem dim_mono (P : Programme) (h : P.Tie) (s) (hm : Monotone Label.dim) : Monotone (P.limit s).T.dim := by
  intro n m hn
  rw [h.dim, h.dim]
  exact Submodule.map_mono (hm hn)
theorem dim_finite (P : Programme) (h : P.Tie) (s) (n) [FiniteDimensional ℂ (Label.dim n)] :
    FiniteDimensional ℂ ((P.limit s).T.dim n) := by
  rw [h.dim]; infer_instance
theorem dim_top (P : Programme) (h : P.Tie) (s) (hl : ∀ V, ∃ n, V ∈ Label.dim n) (V : (P.limit s).T.L) :
    ∃ n, V ∈ (P.limit s).T.dim n := by
  obtain ⟨W, rfl⟩ := h.onto s V
  obtain ⟨n, hn⟩ := hl W
  exact ⟨n, by rw [h.dim]; exact ⟨W, hn, rfl⟩⟩
end LatticeMap
