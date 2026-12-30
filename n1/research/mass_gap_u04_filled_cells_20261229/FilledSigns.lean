import XuGap.FilledPacking

/-!
# Sufficient ordered-word data for a coefficient

The factorial is the factorial of the number of chosen exponential
factors. Packing choices can be fixed outside this ordering. The
order can affect the sign and the value of the contraction.
-/

noncomputable section
namespace XuGap.Filled

variable {Λ ι W : Type} [DecidableEq Λ] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem choices_average (j : ℕ) (q : Fin j.factorial → W)
    {b : ℝ} (h : ∀ i, ‖q i‖ ≤ b) :
    ‖((j.factorial:ℝ)⁻¹) • ∑ i, q i‖ ≤ b := by
  have hj : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hj)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_pos.mpr hj).le).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin j.factorial))) => h i))
    (inv_pos.mpr hj).le).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hj.ne']

/-- Keep only the specified coefficient. The second part allows
actual signed words for all orders, including zero for forbidden
orders and no permutation at all when there is no exponential hit. -/
theorem signed_terms (s : Finset ι) (x : ι → Entry Λ) (L : Finset Λ)
    (u : ℝ) (v : Finset ι → W)
    (h : ∀ t ∈ s.powerset, v t ≠ 0 →
      (↑t : Set ι).PairwiseDisjoint (fun i => (x i).labels) ∧
      t.biUnion (fun i => (x i).labels) = L ∧
      ∃ (j : ℕ) (q : Fin j.factorial → W),
        v t = ((j.factorial:ℝ)⁻¹) • ∑ i, q i ∧
        ∀ i, ‖q i‖ ≤ u * ∏ a ∈ t, (x a).cost) :
    Terms s x L.card u v := by
  intro t ht hv
  obtain ⟨hd, he, j, q, eq, hm⟩ := h t ht hv
  exact ⟨by rw [← he, Finset.card_biUnion hd], eq.symm ▸ choices_average j q hm⟩

#print axioms XuGap.Filled.choices_average
#print axioms XuGap.Filled.signed_terms

end XuGap.Filled
