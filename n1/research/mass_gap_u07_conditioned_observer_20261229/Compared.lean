import PairObserver.Reduction

/-! Replace only the first row factor using the inverse-square error under the same fine law. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
open VacuumRank
variable (E : Resolution ι σ)
  {α : Type} [Fintype α] [DecidableEq α]
  {K : Matrix ι ι ℂ} {U : Matrix α ι ℂ} {J : Matrix α α ℂ}
  (x y : vec ι) {m : ℝ}
variable {γ : Type} [Fintype γ] [DecidableEq γ]
variable {H B : Matrix ι ι ℂ} {W : Matrix γ ι ℂ} {Z : Matrix ι γ ℂ}
  {u V : ℝ}

theorem band_row (T : Matrix α ι ℂ) (h : ‖H‖ ≤ 1) (a : ‖H * K‖ ≤ u) :
    ‖H * K * Uᴴ‖ ≤ u * ‖T‖ + hs ((U-T) * Kᴴ) := by
  have e : H * K * Uᴴ = H * K * Tᴴ + H * (K * (U-T)ᴴ) := by
    rw [← Matrix.mul_assoc,conjTranspose_sub,Matrix.mul_sub,add_sub_cancel]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact mul_le_mul_of_nonneg_right a (norm_nonneg _)
  refine ((Matrix.l2_opNorm_mul H (K * (U-T)ᴴ)).trans
    (mul_le_of_le_one_left (norm_nonneg (K*(U-T)ᴴ)) h)).trans ?_
  have v := hs_bound ((U-T)*Kᴴ)ᴴ
  rw [hs_adjoint,conjTranspose_mul,conjTranspose_conjTranspose] at v
  exact v

theorem compare_row (A : Cut E K H u) (hm : 0 < m)
    (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ))
    (T : Matrix α ι ℂ) (c : u * ‖T‖ + hs ((U-T) * K) ≤ V) :
    RowBound K H U V := by
  constructor
  · have h := band_row (U:=U) T A.high A.upper
    rw [hs_read hm r] at h
    exact h.trans c
  have h := band_row (U:=U) T A.high A.reverse
  rw [conjTranspose_conjTranspose] at h
  exact h.trans c

theorem direct_row (A : Cut E K H u) (c : u * ‖U‖ ≤ V) :
    RowBound K H U V := by
  constructor
  · refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact (mul_le_mul_of_nonneg_right A.upper (norm_nonneg _)).trans c
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_mul_of_nonneg_right A.reverse (norm_nonneg _)).trans c

#print axioms PairObserver.band_row
#print axioms PairObserver.compare_row
#print axioms PairObserver.direct_row

end PairObserver
end
