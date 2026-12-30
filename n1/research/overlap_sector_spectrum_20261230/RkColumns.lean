import RkData

/-! Linear independence of the vectors is equivalent to that of their Gram columns. -/
noncomputable section
open Module
open scoped InnerProductSpace
namespace SectorRank
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]

theorem columns_independent {v : ι → E} :
    LinearIndependent ℂ (columns v) ↔ LinearIndependent ℂ v := by
  constructor
  · intro h
    exact LinearIndependent.of_comp (LinearMap.pi fun i => innerₛₗ ℂ (v i)) h
  · intro h
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro c hc
    let w := ∑ i, c i • v i
    have orth (i : ι) : ⟪v i,w⟫_ℂ = 0 := by
      simpa only [w, inner_sum, inner_smul_right, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, columns, Pi.zero_apply] using congrFun hc i
    have hz : ⟪w,w⟫_ℂ = 0 := by
      calc
        _ = ∑ i, ⟪c i • v i, w⟫_ℂ := sum_inner _ _ _
        _ = 0 := Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, orth i, mul_zero]
    exact h c (inner_self_eq_zero.mp hz)

#print axioms SectorRank.columns_independent
end SectorRank
