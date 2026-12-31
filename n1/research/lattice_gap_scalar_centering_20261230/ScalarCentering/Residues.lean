import ScalarCentering.Space

/-! Exact disintegration at the same cutoff. -/
namespace ScalarCentering

variable {n m : ℕ} {a b : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def tiles (n m : ℕ) : (Grid n × Grid m) ≃ Grid (n * m) :=
  (Equiv.arrowProdEquivProdArrow Axis (fun _ => Fin n) (fun _ => Fin m)).symm.trans
    (Equiv.piCongrRight fun _ => finProdFinEquiv)

theorem tiles_site (hab : a = m * b) (x : Grid n) (r : Grid m) :
    site b (tiles n m (x, r)) = site b r + site a x := by
  ext i
  change (↑((finProdFinEquiv (x i, r i)).val) : ℝ) * b =
    (↑(r i).val : ℝ) * b + (↑(x i).val : ℝ) * a
  rw [finProdFinEquiv_apply_val, hab]
  push_cast
  ring

omit [NormedSpace ℝ E] in
theorem tiles_sum (g : Grid (n * m) → E) :
    (∑ y, g y) = ∑ r : Grid m, ∑ x : Grid n, g (tiles n m (x, r)) := by
  rw [← Equiv.sum_comp (tiles n m) g, Fintype.sum_prod_type, Finset.sum_comm]

theorem grid_card (m : ℕ) : Fintype.card (Grid m) = m ^ 4 := by
  simp [Grid, Axis, Fintype.card_fun]

noncomputable def mean (v : Grid m → E) : E := ((m : ℝ) ^ 4)⁻¹ • ∑ r, v r

theorem mean_const [NeZero m] (v : E) : mean (m := m) (fun _ => v) = v := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  rw [mean, Finset.sum_const, Finset.card_univ, grid_card, ← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_pow, inv_smul_smul₀ (pow_ne_zero 4 hm)]

theorem mean_sub (v w : Grid m → E) :
    mean (fun r => v r - w r) = mean v - mean w := by
  simp only [mean, Finset.sum_sub_distrib, smul_sub]

theorem mean_bound [NeZero m] {H : ℝ} {v : Grid m → E} (h : ∀ r, ‖v r‖ ≤ H) :
    ‖mean v‖ ≤ H := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hsum : ‖∑ r, v r‖ ≤ (m : ℝ) ^ 4 * H := by
    apply (norm_sum_le _ _).trans
    simpa [grid_card, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun r => ‖v r‖) H (fun r _ => h r)
  rw [mean, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ((m : ℝ)^4)⁻¹)]
  apply le_trans (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((m : ℝ)^4)⁻¹))
  rw [inv_mul_cancel_left₀ (pow_ne_zero 4 hm)]

end ScalarCentering

#print axioms ScalarCentering.tiles_site
#print axioms ScalarCentering.tiles_sum
#print axioms ScalarCentering.grid_card
#print axioms ScalarCentering.mean_const
#print axioms ScalarCentering.mean_sub
#print axioms ScalarCentering.mean_bound
