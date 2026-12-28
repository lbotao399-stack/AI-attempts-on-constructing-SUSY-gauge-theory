import XuGap.ChargeCompression

/-!
# Real cutoff exhaustion in every smooth seminorm

This applies to the charge acting on a finite-energy vector, which
can have components in arbitrarily high energy intervals.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)


theorem JointSpectrum.full_slot {e : ℝ} {k : ℕ} (h : (k:ℝ)+1 ≤ e) (v : H) :
    S.resolution.band k (S.cut e v) = S.resolution.band k v := by
  have ht : (↑(k+1:ℕ) : ℝ) ≤ e := by push_cast; exact h
  have ha (x : H) :
      S.resolution.band k (S.cut (k+1:ℕ) x) = S.resolution.band k x := by
    rw [S.intervals (k+1) (Nat.succ_pos _),S.resolution.band_slice,if_pos (Nat.lt_succ_self _)]
  rw [← ha (S.cut e v),← ContinuousLinearMap.mul_apply (S.cut (k+1:ℕ)),S.nested ht,ha]

theorem JointSpectrum.moment_tail (m : ℕ) (v : S.resolution.smooth) {e : ℝ} (he : 0 < e) :
    S.resolution.pieces.p m ((S.input e).includeBand v - v) ≤
      (2 * S.resolution.pieces.p (m+1) v) / e := by
  apply S.resolution.pieces.least
  intro k
  change (1+(k:ℝ))^m * ‖S.resolution.band k (S.cut e v - (v:H))‖ ≤ _
  rw [map_sub]
  rcases le_or_gt ((k:ℝ)+1) e with hk | hk
  · rw [S.full_slot hk,sub_self,norm_zero,mul_zero]
    exact div_nonneg (mul_nonneg (by norm_num) (apply_nonneg _ _)) he.le
  have hw : S.resolution.band k (S.cut e v) = S.cut e (S.resolution.band k v) :=
    congrArg (fun A : H →L[ℂ] H => A v) (S.cut_comm (slice_bounded k) e).eq
  rw [le_div_iff₀ he,hw]
  have hb := S.resolution.pieces.dom (m+1) k v
  change (1+(k:ℝ))^(m+1)*‖S.resolution.band k v‖ ≤ _ at hb
  have hu : ‖S.cut e (S.resolution.band k v) - S.resolution.band k v‖ ≤
      2 * ‖S.resolution.band k v‖ := by
    refine (norm_sub_le _ _).trans ?_
    linarith [(S.cut_band e).apply (S.resolution.band k v)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity))
    (by linarith : e ≤ 1+(k:ℝ)) he.le (by positivity)).trans ?_
  rw [pow_succ] at hb
  linarith

theorem JointSpectrum.smooth_limit {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (m : ℕ) (v : S.resolution.smooth) :
    Tendsto (fun n => S.resolution.pieces.p m ((S.input (a n)).includeBand v - v))
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall (fun _ => apply_nonneg _ _)) ?_
    ((tendsto_const_nhds (x := 2 * S.resolution.pieces.p (m+1) v)).div_atTop ha)
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with n hn
  exact S.moment_tail m v hn

theorem JointSpectrum.form_limit {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (F : PointForm S.resolution.pieces) (x : Momentum) (u v : S.resolution.smooth) :
    Tendsto (fun n => F.read x ((S.input (a n)).includeBand u)
      ((S.input (a n)).includeBand v)) atTop (𝓝 (F.read x u v)) := by
  obtain ⟨δ,ht,h⟩ := F.approximate (S.smooth_limit ha _ u) (S.smooth_limit ha _ v)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => h n x) ht

#print axioms XuGap.JointSpectrum.full_slot
#print axioms XuGap.JointSpectrum.moment_tail
#print axioms XuGap.JointSpectrum.smooth_limit
#print axioms XuGap.JointSpectrum.form_limit

end XuGap
