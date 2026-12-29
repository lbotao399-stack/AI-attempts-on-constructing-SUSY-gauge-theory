import XuGap.Sprint07ActualOverlap

/-! A diagonal test against an arbitrary finite-dimensional range. Only
the unfiltered columns need a second moment. The error is paid in L1. -/

noncomputable section
open Finset Module
open scoped InnerProductSpace
namespace XuGap.ObserverRank
set_option maxHeartbeats 1300000

variable {ι : Type*} [Fintype ι]
  (S : Submodule ℂ (EuclideanSpace ℂ ι))

theorem projection_sum :
    ∑ i, ‖S.orthogonalProjection (EuclideanSpace.basisFun ι ℂ i)‖ ^ 2 =
    (finrank ℂ S : ℝ) := by
  let b := stdOrthonormalBasis ℂ S
  let e := EuclideanSpace.basisFun ι ℂ
  calc
    _ = ∑ i, ∑ j, ‖⟪e i, (b j : EuclideanSpace ℂ ι)⟫_ℂ‖ ^ 2 := by
      apply sum_congr rfl
      intro i _
      rw [← b.sum_sq_norm_inner]
      apply sum_congr rfl
      intro j _
      rw [S.inner_orthogonalProjection_eq_of_mem_left, norm_inner_symm]
    _ = _ := by
      rw [sum_comm]
      have hnorm (j) : ‖(b j : EuclideanSpace ℂ ι)‖ = 1 := b.orthonormal.1 j
      simp only [e.sum_sq_norm_inner,hnorm,one_pow,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem coordinate_bound (z w : EuclideanSpace ℂ ι) (hw : w ∈ S) (i : ι) :
    ‖z i‖ ≤ ‖S.orthogonalProjection (EuclideanSpace.basisFun ι ℂ i)‖ * ‖z‖ + ‖z-w‖ := by
  let e := EuclideanSpace.basisFun ι ℂ i
  let p : EuclideanSpace ℂ ι := S.orthogonalProjection e
  have h : ‖e - p‖ ≤ 1 := by
    have hn : ‖e‖ = 1 := (EuclideanSpace.basisFun ι ℂ).orthonormal.1 i
    have he : ‖e‖ * ‖e‖ = ‖e-p‖ * ‖e-p‖ + ‖p‖ * ‖p‖ := S.orthogonalProjectionFn_norm_sq e
    rw [hn] at he
    nlinarith [sq_nonneg ‖p‖]
  have hz : z i = ⟪p,z⟫_ℂ + ⟪e-p,z-w⟫_ℂ := by
    have he : ⟪e-p,w⟫_ℂ = 0 := Submodule.orthogonalProjection_inner_eq_zero e w hw
    rw [inner_sub_right,he,sub_zero,inner_sub_left,add_sub_cancel]
    exact (EuclideanSpace.basisFun ι ℂ).repr_apply_apply z i
  rw [hz]
  exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _)
    ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)))

def diagonal (z : ι → EuclideanSpace ℂ ι) := ∑ i, ‖z i i‖
def square (z : ι → EuclideanSpace ℂ ι) := ∑ i, ‖z i‖ ^ 2
def error (z w : ι → EuclideanSpace ℂ ι) := ∑ i, ‖z i - w i‖

theorem diagonal_test (z w : ι → EuclideanSpace ℂ ι) (hw : ∀ i, w i ∈ S)
    {u : ℝ} (hu : 0 ≤ u) :
    2*u * (diagonal z - error z w) ≤ square z + u^2 * finrank ℂ S := by
  rw [← projection_sum S]
  unfold diagonal error square
  rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have a := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr
    (coordinate_bound S (z i) (w i) (hw i) i)) (show 0 ≤ 2*u by positivity)
  refine a.trans ?_
  nlinarith [sq_nonneg (‖z i‖ - u*‖S.orthogonalProjection (EuclideanSpace.basisFun ι ℂ i)‖)]

#print axioms XuGap.ObserverRank.projection_sum
#print axioms XuGap.ObserverRank.coordinate_bound
#print axioms XuGap.ObserverRank.diagonal_test

end XuGap.ObserverRank
