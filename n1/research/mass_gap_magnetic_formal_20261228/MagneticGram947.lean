import Mathlib
namespace XuGap.MagneticGram947

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "⟪" x ", " y "⟫" => @inner ℂ E _ x y

theorem antiunitary_pair_orthogonal (J : E → E)
    (hJ : ∀ x y, ⟪J x,J y⟫ = star ⟪x,y⟫)
    (hJ2 : ∀ x, J (J x) = -x) (x : E) :
    ⟪J x,x⟫ = 0 := by
  have h := hJ x (J x)
  rw [hJ2, inner_neg_right] at h
  have hsym : star ⟪x,J x⟫ = ⟪J x,x⟫ := inner_conj_symm _ _
  rw [hsym] at h
  linear_combination (-1/2 : ℂ) * h

theorem antiunitary_pair_norm (J : E → E)
    (hJ : ∀ x y, ⟪J x,J y⟫ = star ⟪x,y⟫) (x : E) :
    ‖J x‖ = ‖x‖ := by
  have h := hJ x x
  have hcself : star ⟪x,x⟫ = ⟪x,x⟫ := inner_conj_symm _ _
  rw [hcself, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖J x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (J x), norm_nonneg x]

theorem orthogonal_equal_norm_pair_bessel (v w t : E)
    (hwt : ⟪w,t⟫ = 0) (hnorm : ‖w‖ = ‖t‖) :
    ‖⟪w,v⟫‖^2 + ‖⟪t,v⟫‖^2 ≤ ‖v‖^2 * ‖w‖^2 := by
  by_cases hw : w = 0
  · have ht : t = 0 := by
      apply norm_eq_zero.mp
      simpa [hw] using hnorm.symm
    simp [hw, ht]
  · have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let c : ℝ := ‖w‖⁻¹
    have hc : 0 ≤ c := inv_nonneg.mpr hp.le
    have hcw : c*‖w‖ = 1 := inv_mul_cancel₀ hp.ne'
    have hct : c*‖t‖ = 1 := by rwa [← hnorm]
    let u : Fin 2 → E := ![(c:ℂ) • w, (c:ℂ) • t]
    have htW : ⟪t,w⟫ = 0 := by
      rw [← inner_conj_symm, hwt, map_zero]
    have hu : Orthonormal ℂ u := by
      constructor
      · intro i
        fin_cases i
        · simpa [u,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc] using hcw
        · simpa [u,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc] using hct
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · change ⟪(c:ℂ) • w,(c:ℂ) • t⟫ = 0
          rw [inner_smul_left,inner_smul_right,hwt]
          simp
        · change ⟪(c:ℂ) • t,(c:ℂ) • w⟫ = 0
          rw [inner_smul_left,inner_smul_right,htW]
          simp
        · exact (hij rfl).elim
    have hB := hu.sum_inner_products_le (s := Finset.univ) v
    rw [Fin.sum_univ_two] at hB
    change ‖⟪(c:ℂ) • w,v⟫‖^2 + ‖⟪(c:ℂ) • t,v⟫‖^2 ≤ ‖v‖^2 at hB
    rw [inner_smul_left,inner_smul_left] at hB
    simp only [norm_mul, RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hc] at hB
    have he := mul_le_mul_of_nonneg_right hB (sq_nonneg ‖w‖)
    have heq : ((c*‖⟪w,v⟫‖)^2+(c*‖⟪t,v⟫‖)^2)*‖w‖^2 =
        ‖⟪w,v⟫‖^2 + ‖⟪t,v⟫‖^2 := by
      calc
        _ = (c*‖w‖)^2*(‖⟪w,v⟫‖^2 + ‖⟪t,v⟫‖^2) := by ring
        _ = _ := by rw [hcw]; ring
    rw [heq] at he
    exact he

/-- The actual four real cross coordinates of the two columns satisfy the
pointwise paired Gram PSD inequality. -/
theorem antiunitary_gram_cross (J : E → E)
    (hJ : ∀ x y, ⟪J x,J y⟫ = star ⟪x,y⟫)
    (hJ2 : ∀ x, J (J x) = -x) (v w : E) :
    (⟪w,v⟫).re^2 + (⟪w,v⟫).im^2 +
    (⟪J w,v⟫).re^2 + (⟪J w,v⟫).im^2 ≤ ‖v‖^2 * ‖w‖^2 := by
  have hback := antiunitary_pair_orthogonal J hJ hJ2 w
  have hwt : ⟪w,J w⟫ = 0 := by rw [← inner_conj_symm, hback, map_zero]
  have h := orthogonal_equal_norm_pair_bessel v w (J w) hwt
    (antiunitary_pair_norm J hJ w).symm
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at h
  simp only [Complex.normSq_apply] at h
  nlinarith only [h]

/-- The off-diagonal quaternionic block uses this exact conjugate sign. -/
theorem antiunitary_gram_cross_sign (J : E → E)
    (hJ : ∀ x y, ⟪J x,J y⟫ = star ⟪x,y⟫)
    (hJ2 : ∀ x, J (J x) = -x) (v w : E) :
    ⟪J v,w⟫ = -star ⟪v,J w⟫ := by
  have h := hJ v (J w)
  rw [hJ2, inner_neg_right] at h
  linear_combination -h

end XuGap.MagneticGram947

#print axioms XuGap.MagneticGram947.antiunitary_pair_orthogonal
#print axioms XuGap.MagneticGram947.antiunitary_pair_norm
#print axioms XuGap.MagneticGram947.orthogonal_equal_norm_pair_bessel
#print axioms XuGap.MagneticGram947.antiunitary_gram_cross
#print axioms XuGap.MagneticGram947.antiunitary_gram_cross_sign
