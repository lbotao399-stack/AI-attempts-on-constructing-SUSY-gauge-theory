import XuGap.WardDefectFactor

/-!
# The sharp nullity gain for an arbitrary mixed border

The reference matrix M can be singular. The dimension in the
exponent is measured after adding both borders.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram
namespace XuGap.WardDefect

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty J] (A M D : Matrix J J ℂ) (X Y : Matrix I J ℂ)

theorem reduced_bound {t : ℝ} (ht : 0 ≤ t) (ha : small A) (hd : small D)
    (h : A = M + (t:ℂ) • D) (he : energy X ≤ Fintype.card I)
    (hf : energy Y ≤ Fintype.card I) :
    ‖(pad A X Y).det‖ ≤ t ^ missing (pad M X Y) := by
  by_cases hu : (pad A X Y).det = 0
  · rw [hu,norm_zero]
    exact pow_nonneg ht _
  have hx := right_of_block A Yᵀ X hu
  have hy := source_right A X Y hu
  obtain ⟨P,hs,hh,hx',hm,hp⟩ := reduced M X Y hy
  have hb := splice_bound A D P X Y ha hd hs hh hx' hx hy he hf
  have eq := congrArg Matrix.det (factor A M D P X Y t h hh hx' hm)
  rw [← hp, Matrix.det_mul,drop_det A] at eq
  rw [← eq, norm_mul,shrink_det _ ht,missing_rank _ (drop_rank M X Y)]
  exact mul_le_of_le_one_left (pow_nonneg ht _) hb

omit [Nonempty J] in
theorem normalized_rank (hu : (pad A X Y).det ≠ 0) :
    (pad M (normalRows X) (normalRows Y)).rank = (pad M X Y).rank := by
  rw [pad_scales,Matrix.det_mul,Matrix.det_mul] at hu
  have hx := left_ne_zero_of_mul (left_ne_zero_of_mul hu)
  have hy := right_ne_zero_of_mul hu
  rw [pad_scales M X Y, Matrix.rank_mul_eq_left_of_isUnit_det _ _
    (isUnit_iff_ne_zero.mpr hy), Matrix.rank_mul_eq_right_of_isUnit_det _ _
    (isUnit_iff_ne_zero.mpr hx)]

theorem pad_bound {t : ℝ} (ht : 0 ≤ t) (ha : small A) (hd : small D)
    (h : A = M + (t:ℂ) • D) :
    ‖(pad A X Y).det‖ ≤
      (∏ i, len (X i)) * (∏ i, len (Y i)) * t ^ missing (pad M X Y) := by
  have hx := Finset.prod_nonneg (s := Finset.univ) (fun i _ => len_nonneg (X i))
  have hy := Finset.prod_nonneg (s := Finset.univ) (fun i _ => len_nonneg (Y i))
  by_cases hu : (pad A X Y).det = 0
  · rw [hu,norm_zero]
    exact mul_nonneg (mul_nonneg hx hy) (pow_nonneg ht _)
  have hb := reduced_bound A M D _ _ ht ha hd h (energy_normalRows X) (energy_normalRows Y)
  rw [missing_rank _ (normalized_rank A M X Y hu)] at hb
  rw [pad_scales A X Y,Matrix.det_mul,Matrix.det_mul,extend_det,extend_det,
    Matrix.det_transpose,norm_mul,norm_mul,weights_det,weights_det,mul_right_comm]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg hx hy)

#print axioms XuGap.WardDefect.reduced_bound
#print axioms XuGap.WardDefect.normalized_rank
#print axioms XuGap.WardDefect.pad_bound

end XuGap.WardDefect
