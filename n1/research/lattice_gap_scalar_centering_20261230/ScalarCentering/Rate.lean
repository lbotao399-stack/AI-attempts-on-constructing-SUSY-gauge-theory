import ScalarCentering.Scales

namespace ScalarCentering

variable {L h C ε γ K B : ℝ}

noncomputable def majorant (L h C ε γ K : ℝ) (t : ℕ) :=
  (2 * C * K / h^2) * pace L (1/10 + ε - γ) t

theorem price_identity (hL : 0 < L) (hh : 0 < h) (C ε γ K : ℝ) (t : ℕ) :
    price L C ε t * ((K * pace L (-γ) t * mesh L h t ^ 2) * (2 * resolution L t))
      / mesh L h t ^ 4 = majorant L h C ε γ K t := by
  have hp := pace_pos hL (-1) t
  unfold price majorant mesh
  have he := cost_exponent hL ε γ t
  generalize (1/10 + ε - γ) = q at he ⊢
  field_simp
  linear_combination 2 * C * K * h ^ 4 * pace L (-1) t ^ 2 * he

theorem price_bound (hL : 1 < L) (hh : 0 < h) (h₁ : h ≤ 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (t : ℕ)
    (hv : B ≤ K * pace L (-γ) t * mesh L h t ^ 2) :
    price L C ε t * (B * (mesh L h t + resolution L t)) / mesh L h t ^ 4 ≤
      majorant L h C ε γ K t := by
  have hL0 : 0 < L := by linarith
  obtain ⟨ha, hl, _⟩ := mesh_hierarchy hL hh h₁ t
  rw [← price_identity hL0 hh]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (price_nonneg hL0 hC _ _)
  exact mul_le_mul hv (by linarith) (by linarith) (hB.trans hv)

theorem geometric_tail {G : Type*} [NormedAddCommGroup G] {v : ℕ → G}
    (hL : 1 < L) (hC : 0 ≤ C) (hK : 0 ≤ K) (hγ : 1/10 + ε < γ)
    (s N : ℕ) (hv : ∀ t ∈ Finset.Ico s N, ‖v t‖ ≤ majorant L h C ε γ K t) :
    ‖∑ t ∈ Finset.Ico s N, v t‖ ≤
      majorant L h C ε γ K s / (1 - L ^ (1/10 + ε - γ)) := by
  have hL0 : 0 < L := by linarith
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum hv).trans
  unfold majorant pace
  rw [← Finset.mul_sum, mul_div_assoc (2 * C * K / h ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact geom_sum_Ico_le_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith))

end ScalarCentering

#print axioms ScalarCentering.price_identity
#print axioms ScalarCentering.price_bound
#print axioms ScalarCentering.geometric_tail
