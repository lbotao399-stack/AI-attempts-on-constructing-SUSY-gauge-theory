import LatticeGap.Nodes

/-! Bookkeeping of the paper proof of `SectorExpansion` (SECTORS.md, §6). Only integer shapes are
needed, all clauses about labels are the same in a sector, and parity squares to one. -/

noncomputable section

open scoped InnerProductSpace Topology

open MeasureTheory Filter Complex GoT GoT.Theory

namespace LatticeGap

theorem par_sq (T : Theory) : T.par * T.par = 1 := by
  rw [Theory.par, ← map_mul]
  have : ((-1, -1) : SL2 × SL2) * (-1, -1) = 1 := by ext <;> simp
  rw [this, map_one]

/-- Formal adjoint: no involution property of `star` is needed. -/
theorem adjoint_left {T : Theory} (hT : Fields T) (V : T.L) (h h' : Test)
    (e : ∀ x, h' x = (starRingEnd ℂ) (h x)) (v w : T.U.smooth) :
    ⟪(T.field V h v : T.H), (w : T.H)⟫_ℂ = ⟪(v : T.H), (T.field (T.star V) h' w : T.H)⟫_ℂ := by
  rw [← inner_conj_symm, hT.field_star V h h' e v w, inner_conj_symm]

end LatticeGap




