import MinorLaw

/-! # Stability of the normalized marked integral

The vacuum may be complex. Controlling the absolute perturbation by half
the original vacuum norm suffices to divide by the perturbed vacuum.
-/
namespace Paper.Occupied

theorem minor_quotient_bound {x y d e : ℂ} {B M ε : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hd : 0 < ‖d‖)
    (hx : ‖x‖ ≤ B*M) (hy : ‖y-x‖ ≤ B*(ε*M)) (he : ‖e-d‖ ≤ ε*M)
    (hs : 2*ε*M ≤ ‖d‖) :
    e ≠ 0 ∧ ‖y/e - x/d‖ ≤ 2*B*ε*(M/‖d‖)*(1+M/‖d‖) := by
  have hhalf : ‖d‖/2 ≤ ‖e‖ := by
    have h := norm_sub_norm_le d e
    rw [norm_sub_rev] at h
    linarith only [h, he, hs]
  have hp := (half_pos hd).trans_le hhalf
  have he0 : e ≠ 0 := norm_pos_iff.mp hp
  have hd0 : d ≠ 0 := norm_pos_iff.mp hd
  refine ⟨he0, ?_⟩
  have hid : y/e - x/d = ((y-x)*d - x*(e-d))/(e*d) := by
    field_simp
    ring
  rw [hid, norm_div, norm_mul, div_le_iff₀ (mul_pos hp hd)]
  calc
    _ ≤ ‖(y-x)*d‖ + ‖x*(e-d)‖ := norm_sub_le _ _
    _ ≤ B*(ε*M)*‖d‖ + B*M*(ε*M) := by
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hy hd.le)
        (mul_le_mul hx he (norm_nonneg _) (mul_nonneg hB hM))
    _ = 2*B*ε*(M/‖d‖)*(1+M/‖d‖) * (‖d‖/2*‖d‖) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhalf hd.le)
      (by positivity)

end Paper.Occupied
