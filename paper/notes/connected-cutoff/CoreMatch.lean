import CoreRatio

/-! # Single-link estimate with the hard coefficient left on the given trajectory -/
set_option maxHeartbeats 800000
namespace Paper.Occupied
open ConnectedCutoff YM Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
noncomputable section

def matchedShift (w : SU2 → ℝ) (d : ℝ) : Prop :=
  ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ g : SU2, size g ^ 2 < δ →
    0 < w g ∧ |Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2| ≤ C * size g ^ 4

theorem core_match_at_shift (D : RG.Clip) {w : SU2 → ℝ} (hw : IsCutoff w) {d : ℝ} (hd : matchedShift w d) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop, 0 < scaleRadius x ∧
      ∀ b : ℝ, x/2 ≤ b → b ≤ 2*x →
        (0 < ∫ g, coreSmooth (b-d) w g ^ 6 ∂haar) ∧
        faceSixthNorm (fun g => |coreSmooth (b-d) w g -
          hiddenWeight 0 (actionCutoff (scaleRadius x) b (flowAction D)) g|) ≤
          A * (x * scaleRadius x ^ 6) * faceSixthNorm (coreSmooth (b-d) w) := by
  obtain ⟨C,δ,hC,hδ,ht⟩ := hd
  obtain ⟨M,hM,ho⟩ := core_outside hw
  obtain ⟨B,hB,hm⟩ := core_haar_quartic hw
  let K := 3 * |1-D.direct| / 16 + C
  refine ⟨2*K+1,by unfold K; positivity,?_⟩
  filter_upwards [core_scale_ready d K hδ,core_tail_shifted M hB] with x h htail
  obtain ⟨hx,hr,hs,hδ',hK,hb⟩ := h
  refine ⟨hr,fun b h₁ h₂ => ?_⟩
  obtain ⟨hl,hu,ha⟩ := hb b h₁ h₂
  have hx0 := zero_lt_one.trans_le hx
  have hi : B * (2*x)^(-(4:ℝ)) ≤ ∫ g, coreSmooth (b-d) w g ^ 6 ∂haar :=
    hm _ _ (by linarith only [hx]) hu
  refine ⟨lt_of_lt_of_le (by positivity) hi,?_⟩
  have hR := (htail _ hl).trans (mul_le_mul_of_nonneg_left hi
    (pow_nonneg (show 0 ≤ x * scaleRadius x ^ 6 by positivity) 6))
  refine core_relative_bound (coreSmooth_bounded _ hw)
    (hiddenWeight_action_bounded _ _ _ (flowAction_smooth D))
    (by unfold K; positivity) (by positivity) ?_ hR
  intro g
  by_cases hg : size g ≤ scaleRadius x
  · obtain ⟨hwg,hlog⟩ := ht g ((pow_le_pow_left₀ (show 0 ≤ size g from norm_nonneg _) hg 2).trans_lt hδ')
    have hc := core_inside D hw hx0 hs ha hg hwg hC hlog hK
    rw [sub_add_cancel] at hc
    refine (pow_le_pow_left₀ (abs_nonneg _) hc 6).trans ?_
    rw [mul_pow]
    exact le_add_of_nonneg_right (mul_nonneg hM (Real.exp_pos _).le)
  · simp only [hiddenWeight,actionCutoff,if_neg hg,mul_zero,sub_zero]
    exact (ho _ _ (by linarith only [hl,hx]) hr.le g (lt_of_not_ge hg)).trans
      (le_add_of_nonneg_left (by positivity))

theorem core_match (D : RG.Clip) {w : SU2 → ℝ} (hw : IsCutoff w) :
    ∃ d A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop, 0 < scaleRadius x ∧
      ∀ b : ℝ, x/2 ≤ b → b ≤ 2*x →
        (0 < ∫ g, coreSmooth (b-d) w g ^ 6 ∂haar) ∧
        faceSixthNorm (fun g => |coreSmooth (b-d) w g -
          hiddenWeight 0 (actionCutoff (scaleRadius x) b (flowAction D)) g|) ≤
          A * (x * scaleRadius x ^ 6) * faceSixthNorm (coreSmooth (b-d) w) := by
  obtain ⟨d,hd⟩ := core_log_shift hw
  exact ⟨d,core_match_at_shift D hw hd⟩

end
end Paper.Occupied
