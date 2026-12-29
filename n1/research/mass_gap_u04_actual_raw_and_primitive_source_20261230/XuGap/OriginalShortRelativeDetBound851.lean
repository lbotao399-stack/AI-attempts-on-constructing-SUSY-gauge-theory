import XuGap.OriginalShortDetJacobi851
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Basic
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix
open scoped BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]
/- Local trace estimate for the actual fixed target matrices: only
sum the changed entries, not the full target dimension times the
operator error. The bound on inverse entries follows from the
actual inverse spectral floor on that target. -/
omit [DecidableEq ι] in
theorem originalShortTraceLocal851 (U D:Matrix ι ι ℂ)(C:ℝ)
    (h:∀ i j,‖U i j‖≤C):
    |(Matrix.trace (U*D)).re|≤C*∑ i,∑ j,‖D j i‖:=by
  calc
    _≤‖Matrix.trace (U*D)‖:=Complex.abs_re_le_norm _
    _≤∑ i,‖(U*D) i i‖:=by
      rw [Matrix.trace]
      exact norm_sum_le _ _
    _≤∑ i,∑ j,‖U i j*D j i‖:=by
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.mul_apply]
      exact norm_sum_le _ _
    _≤∑ i,∑ j,C*‖D j i‖:=by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)
    _=_:=by simp_rw [←Finset.mul_sum]
/-- Exact real positive determinant logarithm on the literal convex
fixed target segment. No complex square-root branch and no moving
occupied basis. Actual positive floor/entry bound are explicit. -/
theorem originalShortRelativeLogDetBound851 (G D:Matrix ι ι ℂ)(C:ℝ)
    (hpos:∀ t∈Set.Icc (0:ℝ) 1,0<((G+(t:ℂ)•D).det).re)
    (hreal:∀ t∈Set.Icc (0:ℝ) 1,((G+(t:ℂ)•D).det).im=0)
    (hInv:∀ t∈Set.Icc (0:ℝ) 1,∀ i j,‖((G+(t:ℂ)•D)⁻¹) i j‖≤C):
    |Real.log ((G+D).det).re-Real.log G.det.re|≤C*∑ i,∑ j,‖D j i‖:=by
  let f:=fun t:ℝ=>Real.log ((G+(t:ℂ)•D).det).re
  let f':=fun t:ℝ=>(Matrix.trace ((G+(t:ℂ)•D)⁻¹*D)).re
  have hD:∀ t∈Set.Icc (0:ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc (0:ℝ) 1) t:=by
    intro t ht
    exact (originalShortLogDetAffineDeriv851 G D t (hpos t ht) (hreal t ht)).hasDerivWithinAt
  have hB:∀ t∈Set.Ico (0:ℝ) 1,‖f' t‖≤C*∑ i,∑ j,‖D j i‖:=by
    intro t ht
    exact originalShortTraceLocal851 _ _ C (hInv t (Set.Ico_subset_Icc_self ht))
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01' hD hB
  simpa [f,Real.norm_eq_abs] using hh
/-- The rectangular scalar is half the real log target Gram
 determinant, so its local change has precisely the half factor. -/
theorem originalShortRelativePairedLogBound851 (G D:Matrix ι ι ℂ)(C:ℝ)
    (hpos:∀ t∈Set.Icc (0:ℝ) 1,0<((G+(t:ℂ)•D).det).re)
    (hreal:∀ t∈Set.Icc (0:ℝ) 1,((G+(t:ℂ)•D).det).im=0)
    (hInv:∀ t∈Set.Icc (0:ℝ) 1,∀ i j,‖((G+(t:ℂ)•D)⁻¹) i j‖≤C):
    |Real.log ((G+D).det).re/2-Real.log G.det.re/2|≤(C/2)*∑ i,∑ j,‖D j i‖:=by
  have h:=originalShortRelativeLogDetBound851 G D C hpos hreal hInv
  rw [←sub_div,abs_div,abs_of_nonneg (show 0≤(2:ℝ) by norm_num)]
  have hh:=div_le_div_of_nonneg_right h (by norm_num : 0≤(2:ℝ))
  simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hh
#print axioms originalShortTraceLocal851
#print axioms originalShortRelativeLogDetBound851
#print axioms originalShortRelativePairedLogBound851
end
end XuGap.NativeSchwartz
