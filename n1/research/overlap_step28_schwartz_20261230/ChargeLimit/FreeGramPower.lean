import ChargeLimit.FreeGramBare

/-! Power counting at a single regulator. All constants and powers are explicit and no phase of the signed pair is assumed. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.FreeGram

variable {M C κ δ ε K : ℝ} {b d t y u v : ℂ}

def size (M δ : ℝ) := M ^ (-(1:ℝ)/2+2*δ)

lemma size_pos (hm : 0 < M) (δ : ℝ) : 0 < size M δ := Real.rpow_pos_of_pos hm _

lemma square_size (hm : 0 < M) (C δ : ℝ) :
    C * size M δ * (C * size M δ) = C^2 * (M ^ (1-4*δ))⁻¹ := by
  rw [mul_mul_mul_comm,← sq,size,← Real.rpow_add hm,← Real.rpow_neg hm.le]
  ring_nf

theorem lower_power (hm : 0 < M) (hc : 0 < C)
    (hu : ‖u‖ ≤ C * size M δ) (hv : ‖v‖ ≤ C * size M δ) (ht : κ ≤ ‖u * v * t‖) :
    κ / C^2 * M ^ (1-4*δ) ≤ ‖t‖ := by
  have hw := mul_pos hc (size_pos hm δ)
  have hs : κ ≤ C * size M δ * (C * size M δ) * ‖t‖ := by
    rw [norm_mul,norm_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hu hv (norm_nonneg _) hw.le) (norm_nonneg _))
  rw [square_size hm,mul_assoc,inv_mul_eq_div] at hs
  have hp : 0 < M ^ (1-4*δ) := Real.rpow_pos_of_pos hm _
  exact (le_div_iff₀ hp).mp ((div_le_iff₀' (sq_pos_of_pos hc)).mpr hs)

theorem upper_power (hm : 0 < M) (hk : 0 < κ)
    (ht : κ * M ^ (1-4*δ) ≤ ‖t‖) (he : b = y * t + d)
    (hs : ‖b‖ + ‖d‖ ≤ K * M ^ (-1+2*ε)) :
    ‖y‖ ≤ (K/κ) * M ^ (-2+4*δ+2*ε) := by
  have hp : 0 < M ^ (1-4*δ) := Real.rpow_pos_of_pos hm _
  have hi : ‖y‖ * (κ * M ^ (1-4*δ)) ≤ K * M ^ (-1+2*ε) := by
    refine (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans ?_
    rw [← norm_mul,eq_sub_of_add_eq he.symm]
    exact (norm_sub_le _ _).trans hs
  rw [← le_div_iff₀ (mul_pos hk hp),mul_div_mul_comm,← Real.rpow_sub hm] at hi
  rwa [show -1+2*ε-(1-4*δ) = -2+4*δ+2*ε by ring] at hi

end ChargeLimit.FreeGram
