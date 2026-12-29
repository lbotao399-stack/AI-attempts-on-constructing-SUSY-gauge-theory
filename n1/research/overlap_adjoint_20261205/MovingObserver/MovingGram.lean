import MovingKernel

/-! Quantitative comparison to the normalized uncut observer, including
zero Gram eigenvalues. The comparison uses the full-domain bound. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open LinearMap
variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
  (B : X →ₗ[ℂ] Y) {σ : ℝ}

theorem gram_spectral_bound (hc : ∀ x, ‖B x‖^2 ≤ σ^2 * ‖x‖^2)
    (i : Fin (Module.finrank ℂ Y)) : gramEnergy B i ≤ σ^2 := by
  have h := hc (adjoint B (gramBasis B i))
  have hi : B (adjoint B (gramBasis B i)) = (gramEnergy B i : ℂ) • gramBasis B i :=
    (gram_symmetric B).apply_eigenvectorBasis rfl i
  rw [hi, gram_norm, norm_smul, OrthonormalBasis.norm_eq_one, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at h
  rcases lt_or_ge 0 (gramEnergy B i) with he|he
  · rw [pow_two (gramEnergy B i)] at h
    exact le_of_mul_le_mul_right h he
  · exact he.trans (sq_nonneg _)

theorem polar_coordinate (x : X) (i : Fin (Module.finrank ℂ Y)) :
    ‖(gramBasis B).repr (B x) i‖^2 =
      gramEnergy B i * ‖(gramBasis B).repr (normalized B x) i‖^2 := by
  rw [normalized_coord]
  by_cases hi : 0 < gramEnergy B i
  · rw [norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs,
      inv_pow, Real.sq_sqrt hi.le, ← mul_assoc, mul_inv_cancel₀ hi.ne', one_mul]
  · have hz : adjoint B (gramBasis B i) = 0 := by
      have hn := (gram_norm B i).le.trans (le_of_not_gt hi)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _)))
    rw [OrthonormalBasis.repr_apply_apply, ← adjoint_inner_left, hz, inner_zero_left]
    simp

theorem polar_bound (hc : ∀ x, ‖B x‖^2 ≤ σ^2 * ‖x‖^2) (x : X) :
    ‖B x‖^2 ≤ σ^2 * ‖normalized B x‖^2 := by
  rw [← parseval (gramBasis B), ← parseval (gramBasis B) (normalized B x), mul_sum]
  apply sum_le_sum
  intro i _
  rw [polar_coordinate]
  exact mul_le_mul_of_nonneg_right (gram_spectral_bound B hc i) (sq_nonneg _)

theorem gram_floor (hs : 0 < σ) (hc : ∀ x, ‖B x‖^2 ≤ σ^2 * ‖x‖^2)
    {ε : ℝ} (x : X) (hl : σ^2 * ((1-ε) * ‖x‖^2) ≤ ‖B x‖^2) :
    (1-ε) * ‖x‖^2 ≤ ‖normalized B x‖^2 :=
  le_of_mul_le_mul_left (hl.trans (polar_bound B hc x)) (sq_pos_of_pos hs)

#print axioms XuGap.MovingObserver.gram_spectral_bound
#print axioms XuGap.MovingObserver.polar_coordinate
#print axioms XuGap.MovingObserver.polar_bound
#print axioms XuGap.MovingObserver.gram_floor

end XuGap.MovingObserver
