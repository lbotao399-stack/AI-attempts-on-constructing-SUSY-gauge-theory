import XuGap.TimeLift

/-!
# A normalized profile differs from the fixed step derivative by a compact time derivative
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
variable {h : ℝ → ℝ} {r R : ℝ}


theorem profile_change (hR : 1 ≤ R) (hh : ContDiff ℝ ∞ h)
    (hs : ∀ s, R < |s| → h s = 0) (hm : (∫ s, h s) = 1) :
    ∃ w : HookFn, InStrip R w ∧ (∀ i, i ≠ 0 → hookD i w = 0) ∧
      timeLift h hh - hookD 0 (hookTheta 1) = hookD 0 w := by
  have hc : HasCompactSupport h := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ) R)
    intro s he
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    exact le_of_not_gt fun k => he (hs s k)
  have hd : ContDiff ℝ ∞ (deriv (hookStep 1)) :=
    (contDiff_infty_iff_deriv.mp (hookStep_smooth 1)).2
  let g := fun t => h t - deriv (hookStep 1) t
  have hz (t : ℝ) (ht : R < |t|) : g t = 0 := by
    unfold g
    rw [hs t ht,(hookStep_const zero_lt_one (hR.trans_lt ht)).deriv_eq,
      deriv_const',sub_zero]
  have hi : (∫ s, g s) = 0 := by
    unfold g
    rw [integral_sub (hh.continuous.integrable_of_hasCompactSupport hc)
      (hd.continuous.integrable_of_hasCompactSupport (hookStep_compact zero_lt_one)),
      hm,hookStep_mass zero_lt_one,sub_self]
  obtain ⟨w,hw,e,d⟩ := timeLift_compact_derivative (hh.sub hd) hz hi
  refine ⟨w,hw,e,?_⟩
  ext x
  change h (timePart x) - (hookD 0 (hookTheta 1)).val x = (hookD 0 w).val x
  rw [hookD_theta,if_pos rfl,d]

#print axioms XuGap.profile_change

end XuGap
