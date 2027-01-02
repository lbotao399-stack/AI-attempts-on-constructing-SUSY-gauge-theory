import SignedRows.SeriesCap
import GroupedPaths.EndBlocks

/-! Extract the two original row blocks before undoing the auxiliary diagonal factors. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {Ω F G J : Type} [Fintype F] [Fintype G] [Fintype J] {α c R : ℝ}
  {l : F → ℝ} {r : G → ℝ} {t : J → ℝ} {X : Paths Ω α (F ⊕ G) J}

theorem weighted.split (h : weighted X.price (Sum.elim l r) t c) :
    weighted X.upper.price l t c ∧ weighted X.lower.price r t c := by
  have eq (j : J) : (∑ i, X.upper.price i j * l i) + (∑ i, X.lower.price i j * r i) ≤
      c * t j := by
    have a := h.col j
    rw [Fintype.sum_sum_type] at a
    exact a
  constructor
  · refine ⟨X.upper.nonneg,h.pos,fun i => h.lhs (.inl i),h.rhs,
      fun i => h.row (.inl i),fun j => ?_⟩
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      mul_nonneg (X.lower.nonneg i j) (h.lhs (.inr i)).le)).trans (eq j)
  · refine ⟨X.lower.nonneg,h.pos,fun i => h.lhs (.inr i),h.rhs,
      fun i => h.row (.inr i),fun j => ?_⟩
    exact (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ =>
      mul_nonneg (X.upper.nonneg i j) (h.lhs (.inl i)).le)).trans (eq j)

theorem relativeBoth.fine (h : relativeBoth X.price (Sum.elim l r) t c) :
    relativeBoth X.upper.price l t c := by
  refine ⟨fun i => h.1 (.inl i),fun j => ?_⟩
  have z := h.2 j
  rw [Fintype.sum_sum_type] at z
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans z

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.weighted.split
#print axioms XuGap.SignedRows.relativeBoth.fine
