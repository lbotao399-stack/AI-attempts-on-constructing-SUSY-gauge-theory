import CoreMatch

/-! # Summable comparison of the two normalized effective interactions -/
set_option maxHeartbeats 650000
namespace Paper.Occupied
open ConnectedCutoff YM Filter MeasureTheory
open scoped Topology
noncomputable section

theorem starRatio_matched_at_shift (D : RG.Clip) {w : SU2 → ℝ} (hw : IsCutoff w) {d : ℝ} (hd : matchedShift w d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ b : ℝ, x/2 ≤ b → b ≤ 2*x →
      ∀ {N : ℕ+} (y : Lattice N) (U : GaugeField (N*2)),
      |starRatio (b-d) w y U -
        starRatio 0 (actionCutoff (scaleRadius x) b (flowAction D)) y U| ≤
        C * (x * scaleRadius x ^ 6) := by
  obtain ⟨A,hA,h⟩ := core_match_at_shift D hw hd
  refine ⟨12*A,by positivity,?_⟩
  filter_upwards [h] with x hx
  intro b h₁ h₂ N y U
  obtain ⟨hp,he⟩ := hx.2 b h₁ h₂
  have hr : 0 < faceSixthNorm (coreSmooth (b-d) w) := Real.rpow_pos_of_pos hp _
  refine (starRatio_smooth_sharp (b-d) hw hx.1 b (flowAction_smooth D) y U).trans ?_
  simp only [coreSmooth_unit (b-d) hw]
  have hnorm := faceSixthNorm_normalize hp (coreSmooth_bounded _ hw)
    (hiddenSix_sharp b (flowAction_smooth D) hx.1).2
    (hiddenWeight_action_bounded 0 (scaleRadius x) b (flowAction_smooth D))
  refine (mul_le_mul_of_nonneg_left hnorm (by norm_num : (0:ℝ) ≤ 6)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hr]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2)) (by norm_num : (0:ℝ) ≤ 6)).trans_eq ?_
  ring

theorem starRatio_matched (D : RG.Clip) {w : SU2 → ℝ} (hw : IsCutoff w) :
    ∃ d C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ b : ℝ, x/2 ≤ b → b ≤ 2*x →
      ∀ {N : ℕ+} (y : Lattice N) (U : GaugeField (N*2)),
      |starRatio (b-d) w y U -
        starRatio 0 (actionCutoff (scaleRadius x) b (flowAction D)) y U| ≤
        C * (x * scaleRadius x ^ 6) := by
  obtain ⟨d,hd⟩ := core_log_shift hw
  exact ⟨d,starRatio_matched_at_shift D hw hd⟩

theorem starRatio_summable (D : RG.Clip) {w : SU2 → ℝ} (hw : IsCutoff w) :
    ∃ d : ℝ, ∀ {x b : ℕ → ℝ} {c : ℝ}, 0 < c →
      (∀ᶠ j : ℕ in atTop, c*j ≤ x j) →
      (∀ᶠ j in atTop, x j/2 ≤ b j ∧ b j ≤ 2*x j) →
      ∀ {N : ℕ → ℕ+} (y : ∀ j, Lattice (N j)) (U : ∀ j, GaugeField (N j*2)),
      Summable (fun j => |starRatio (b j-d) w (y j) (U j) -
        starRatio 0 (actionCutoff (scaleRadius (x j)) (b j) (flowAction D)) (y j) (U j)|) := by
  obtain ⟨d,C,_,h⟩ := starRatio_matched D hw
  refine ⟨d,fun {x b c} hc hx hb {N} y U => ?_⟩
  have ht := tendsto_atTop_mono' atTop hx (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  apply scale_error_summable (C:=C) hc hx
  filter_upwards [ht.eventually h,hb] with j hj hb'
  exact hj (b j) hb'.1 hb'.2 _ _

end
end Paper.Occupied
