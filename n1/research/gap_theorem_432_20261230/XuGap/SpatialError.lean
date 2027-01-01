import XuGap.ScaledSpatial

/-!
# A narrow spatial average and the compression on the unit band

The error is controlled by the radius of the test, uniformly in the
chosen physical energy. Only the input and output waves on the first
interval enter the comparison with the unsmeared point.
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem sandwich_change {A B A' B' X : H →L[ℂ] H} {L : ℝ}
    (ha : ‖A - A'‖ ≤ L) (hb : ‖B - B'‖ ≤ L)
    (ha' : ‖A'‖ ≤ 1) (hb' : ‖B‖ ≤ 1) :
    ‖A*X*B - A'*X*B'‖ ≤ 2 * L * ‖X‖ := by
  have h : A*X*B - A'*X*B' = (A-A')*X*B + A'*X*(B-B') := by
    rw [sub_mul,sub_mul,mul_sub]
    abel
  rw [h]
  have hu := (norm_mul_le ((A-A')*X) B).trans (mul_le_of_le_one_right (norm_nonneg _) hb')
  have hv := (norm_mul_le A' X).trans (mul_le_of_le_one_left (norm_nonneg _) ha')
  have h1 := hu.trans ((norm_mul_le _ X).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
  have h2 := (norm_mul_le (A'*X) (B-B')).trans (mul_le_mul hv hb (norm_nonneg _) (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

variable (S : JointSpectrum H) {D : ℝ → H →L[ℂ] H} {C : ℝ} {m : ℕ}

variable [CompleteSpace H]

end XuGap
