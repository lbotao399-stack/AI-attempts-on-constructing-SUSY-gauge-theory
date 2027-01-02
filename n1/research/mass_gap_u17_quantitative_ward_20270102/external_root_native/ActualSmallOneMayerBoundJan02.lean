import ActualCorrectedCurrentMayerDispatchBoundsJan02
import B7ActualOldShortGradedMayer432

/-! A genuinely small one-Mayer receiver. The preceding compact
helper exp(B)+1 is NOT a small-grade price. At a genuine delayed
small exponent B<=1 the native Mathlib complex estimate gives 2B.
No claim of external native coimport replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked

theorem actualSmallOneMayerBoundJan02 (x:ℂ) (B:ℝ)
    (hx:‖x‖≤B) (hsmall:B≤1):
    ‖Complex.exp x-1‖≤2*B :=
  (Complex.norm_exp_sub_one_le (hx.trans hsmall)).trans
    (mul_le_mul_of_nonneg_left hx (by norm_num))

theorem actualSmallProfileExponentBoundJan02(pref value:ℂ)(p B:ℝ)
    (hp:0≤p∧p≤1)(hv:‖value‖≤B)(hsmall:‖pref‖*B≤1):
    ‖Complex.exp (-pref*(p:ℂ)*value)-1‖≤2*(‖pref‖*B):=by
  have hn:0≤B:=(norm_nonneg _).trans hv
  apply actualSmallOneMayerBoundJan02 _ _ _ hsmall
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp.1]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg pref,hp.2]) hn)

/-- Original actual internal graded exponent, one Mayer. The caller
uses the same true separate positive grade bounds before summing. -/
theorem actualSmallOriginalGradeMayerBoundJan02(q:Fin 3→ℂ)(ζ:ℂ)
    (B:Fin 3→ℝ)(h:∀i,‖q i‖≤B i)
    (hsmall:(∑i:Fin 3,‖ζ‖^(i.val+1)*B i)≤1):
    ‖actualOldGradedShortMayer432 q ζ‖≤2*(∑i:Fin 3,‖ζ‖^(i.val+1)*B i):=by
  unfold actualOldGradedShortMayer432
  apply actualSmallOneMayerBoundJan02 _ _ _ hsmall
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (h i) (by positivity)

end Step17Source.Occupied.Marked
