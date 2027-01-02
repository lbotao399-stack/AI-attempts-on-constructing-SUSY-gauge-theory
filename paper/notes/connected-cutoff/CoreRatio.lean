import CorePoint
import CoreIntegral

/-! # Matching the smooth inverse coupling to the prescribed hard one -/
set_option maxHeartbeats 650000
namespace Paper.Occupied
open ConnectedCutoff YM Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
noncomputable section

theorem core_tail_shifted (M : ℝ) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ x : ℝ in atTop, ∀ β : ℝ, x/4 ≤ β →
      M * Real.exp (-3 * β * scaleRadius x ^ 2) ≤
        (x * scaleRadius x ^ 6)^6 * (B * (2*x) ^ (-(4:ℝ))) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (16*M/B),
    core_radius_log_sq,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (32:ℝ))]
    with x hx hM hr hl
  intro β hb
  have hx0 := zero_lt_one.trans_le hx
  have he : x^17 * Real.exp (-3 * β * scaleRadius x ^ 2) ≤ 1 := by
    have hs : 17 * Real.log x ≤ 3*β * scaleRadius x ^ 2 := by
      nlinarith only [hr,mul_le_mul_of_nonneg_right hb (sq_nonneg (scaleRadius x)),
        mul_le_mul_of_nonneg_right hl (Real.log_nonneg hx),Real.log_nonneg hx]
    rw [← Real.rpow_ofNat,Real.rpow_def_of_pos hx0,← Real.exp_add,Real.exp_le_one_iff]
    linarith only [hs]
  have hs : 1 ≤ x * scaleRadius x ^ 2 :=
    (one_le_pow₀ (show 1 ≤ Real.log x by linarith only [hl]) (n:=2)).trans hr
  have hE : 1 ≤ x^2 * (x * scaleRadius x ^ 6) := by
    rw [show x^2 * (x * scaleRadius x ^ 6) = (x * scaleRadius x ^ 2)^3 by ring]
    exact one_le_pow₀ hs
  rw [Real.rpow_neg (by positivity : 0 ≤ 2*x),Real.rpow_ofNat]
  apply le_of_mul_le_mul_left _ (show 0 < 16 * x^16 by positivity)
  calc
    _ = (16*M) * (x^16 * Real.exp (-3 * β * scaleRadius x ^ 2)) := by ring
    _ ≤ (x*B) * (x^16 * Real.exp (-3 * β * scaleRadius x ^ 2)) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hB).mp hM) (by positivity)
    _ = B * (x^17 * Real.exp (-3 * β * scaleRadius x ^ 2)) := by ring
    _ ≤ B * (x^2 * (x * scaleRadius x ^ 6))^6 :=
      mul_le_mul_of_nonneg_left (he.trans (one_le_pow₀ hE)) hB.le
    _ = _ := by field_simp; ring

theorem coreSmooth_eq (β : ℝ) (w : SU2 → ℝ) :
    coreSmooth β w = (Real.exp (-β) / w 1) • hiddenWeight β w := by
  funext g
  simp only [coreSmooth,core_size,Pi.smul_apply,smul_eq_mul,hiddenWeight]
  rw [show -(β/2) * (2 - (Matrix.trace g.val).re) =
    -β + β/2 * (Matrix.trace g.val).re by ring,Real.exp_add]
  ring

theorem coreSmooth_bounded (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w) :
    Measurable (coreSmooth β w) ∧ ∃ C : ℝ, ∀ g, ‖coreSmooth β w g‖ ≤ C := by
  have hc : Continuous (coreSmooth β w) := by
    rw [coreSmooth_eq]
    exact (hiddenWeight_continuous_of β hw.continuous).const_smul _
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨hc.measurable,C,fun g => hC g (Set.mem_univ g)⟩

theorem coreSmooth_unit (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w) (g : SU2) :
    unitFace β w g = coreSmooth β w g / faceSixthNorm (coreSmooth β w) := by
  have h := hiddenWeight_bounded β hw
  obtain ⟨C,hC⟩ := h.2
  have hm : MemLp (hiddenWeight β w) 6 haar :=
    MemLp.of_bound h.1.aestronglyMeasurable C (ae_of_all _ hC)
  have hp := div_pos (Real.exp_pos (-β)) hw.one
  rw [coreSmooth_eq,faceSixthNorm_const_smul _ hm,abs_of_pos hp,Pi.smul_apply,
    smul_eq_mul,mul_div_mul_left _ _ hp.ne']
  rfl

end
end Paper.Occupied
