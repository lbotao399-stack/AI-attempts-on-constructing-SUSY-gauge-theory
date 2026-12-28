import XuGap.MarkedHaar

/-!
# Uniform determinant control for the massless overlap

Compactness supplies only a temporary bound in each dimension.
Taking arbitrarily high powers removes all dimensional constants.
-/

noncomputable section
open Matrix Metric
open scoped Matrix.L2OpNorm
namespace XuGap

theorem block_det_le_one {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : CBlock I} (h : ‖A‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  have hc : Continuous (fun M : CBlock I => ‖M.det‖) :=
    (continuous_id.matrix_det).norm
  have h₀ : A ∈ closedBall (0 : CBlock I) 1 := by rwa [mem_closedBall,dist_zero_right]
  obtain ⟨B,_,hb⟩ := (isCompact_closedBall (0 : CBlock I) 1).exists_isMaxOn ⟨A,h₀⟩ hc.continuousOn
  by_contra! ht
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ‖B.det‖ ht
  have hm : A^k ∈ closedBall (0 : CBlock I) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) h)
  have hv : ‖(A^k).det‖ ≤ ‖B.det‖ := hb hm
  rw [det_pow, norm_pow] at hv
  exact not_le_of_gt hk hv

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)}

theorem chargedOverlap.contracts (h : chargedOverlap D) : ‖D‖ ≤ 1 := by
  have he := norm_add_le (star D) D
  rw [h.circle, norm_smul, CStarRing.norm_star_mul_self, norm_star, Real.norm_of_nonneg
    (show (0:ℝ) ≤ 2 by norm_num)] at he
  nlinarith

theorem chargedOverlap.pf_cap (h : chargedOverlap D) (hn : Even n) :
    (chargePf D).re ≤ 1 := by
  have hd := block_det_le_one h.contracts
  rw [← chargePf_square hn h.charge, norm_pow] at hd
  exact (Complex.re_le_norm _).trans (by nlinarith)

end XuGap

#print axioms XuGap.block_det_le_one
#print axioms XuGap.chargedOverlap.contracts
#print axioms XuGap.chargedOverlap.pf_cap
