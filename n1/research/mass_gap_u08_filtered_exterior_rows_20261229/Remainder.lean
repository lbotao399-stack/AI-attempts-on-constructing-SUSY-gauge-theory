import ExteriorRead.Pair

/-! The exact scalar obstruction to controlling both endpoints on
the unprojected retained output. -/
namespace ExteriorRead
open Matrix
open scoped InnerProductSpace
variable {κ τ ι α E : Type} [Fintype κ] [Fintype τ] [Fintype ι] [Fintype α]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ξ : E}

theorem parallel_bounds (U : Creator ξ) (v : E) (a : ℂ) :
    0 ≤ ‖U.A v + a • ξ‖ - ‖ξ‖ * ‖a‖ ∧
    ‖U.A v + a • ξ‖ - ‖ξ‖ * ‖a‖ ≤ ‖U.A v‖ := by
  rw [mul_comm ‖ξ‖, ← norm_smul]
  constructor
  · apply sub_nonneg.mpr
    have h : ⟪U.A v, a • ξ⟫_ℂ = 0 := by
      rw [inner_smul_right, creator_orthogonal, mul_zero]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h]
    exact le_add_of_nonneg_left (mul_self_nonneg _)
  · exact sub_le_iff_le_add.mpr (norm_add_le _ _)

theorem parallel_identity (U : Creator ξ) (v : E) (a : ℂ) :
    ⟪ξ, U.A v + a • ξ⟫_ℂ = a * ⟪ξ, ξ⟫_ℂ := by
  rw [inner_add_right, inner_smul_right, ← inner_conj_symm ξ (U.A v),
      creator_orthogonal, map_zero, zero_add]

theorem remainder_price (X : Matrix α ι ℂ) {R T : ℝ} (L : Frame κ ι R) (G : Frame τ ι T)
    (U : κ → Creator ξ) (W : τ → E) (b : κ → τ → ℂ)
    (hl : ∀ i, ‖(U i).A ξ‖ = ‖col X L i‖) (hg : ∀ j, ‖W j‖ = ‖col X G j‖)
    {m d f : ℝ} (hr : 0 ≤ R) (ht : 0 ≤ T) (hm : 0 ≤ m)
    (hz : 0 < ‖ξ‖) (hv : m*energy X ≤ 2*d*‖ξ‖*f) :
    let loss := (∑ i, ∑ j, ‖(U i).A (W j) + b i j • ξ‖) - ‖ξ‖ * total b
    0 ≤ loss ∧ m*loss ≤ 2*d*(R*T)*f := by
  dsimp only
  have he : ‖ξ‖ * total b = ∑ i, ∑ j, ‖ξ‖ * ‖b i j‖ := by
    simp only [total, Finset.mul_sum]
  simp only [he, ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      (parallel_bounds (U i) (W j) (b i j)).1
  · apply le_of_mul_le_mul_left _ hz
    rw [mul_left_comm ‖ξ‖ m]
    apply le_trans _ (show m*((∑ i, ‖col X L i‖) * (∑ j, ‖col X G j‖)) ≤
        ‖ξ‖ * (2*d*(R*T)*f) from ?_)
    · apply mul_le_mul_of_nonneg_left _ hm
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [← hl, ← hg]
      exact (mul_le_mul_of_nonneg_left
        (parallel_bounds (U i) (W j) (b i j)).2 hz.le).trans (creator_bound _ _)
    · have h₁ := mul_le_mul_of_nonneg_left (two_column_sum X L G hr ht) hm
      have h₂ := mul_le_mul_of_nonneg_left hv (mul_nonneg hr ht)
      linarith

end ExteriorRead

#print axioms ExteriorRead.parallel_bounds
#print axioms ExteriorRead.parallel_identity
#print axioms ExteriorRead.remainder_price
