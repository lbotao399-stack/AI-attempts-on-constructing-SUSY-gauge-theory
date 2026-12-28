import D4Bridge.RateSpread

/-! Growth at the upper end comes from the original point form.
The height-one coarse rings suffice at the low end. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)
    (A : PointForm S.resolution.pieces) (d : ℝ)

theorem rate_growth (hd : 0 ≤ d) {e₀ C : ℝ} (he : 0 < e₀)
    (h : ∀ e, 0 < e → e ≤ e₀ → ‖originOp A e‖ ≤ C * e^d) :
    ∃ B n, FieldGrowth (originOp A) d B n := by
  let B := max (fieldConstant A) (max C (fieldConstant A * 2^(fieldDegree A) / e₀^d))
  have hB := le_max_left (fieldConstant A) (max C (fieldConstant A * 2^(fieldDegree A) / e₀^d))
  have hc := fieldConstant_nonneg A
  refine ⟨B,fieldDegree A,hd,hc.trans hB,?_,?_⟩
  · intro e h0 h1
    rcases le_total e e₀ with h' | h'
    · exact (h e h0 h').trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
    have hk : fieldConstant A * 2^(fieldDegree A) / e₀^d ≤ B :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact (physicalPoint_bound A h0.le 0).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : 1+e ≤ 2) _) hc).trans
        (((div_le_iff₀ (by positivity : 0 < e₀^d)).mp hk).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow he.le h' hd) (hc.trans hB))))
  · intro e h1
    have h0 := zero_le_one.trans h1
    exact (physicalPoint_bound A h0 0).trans
      (mul_le_mul_of_nonneg_right hB (by positivity))

theorem rate_envelope (hd : 0 ≤ d)
    (h : CoarseRings atTop (cutOrbit S dyadicEnergy (rateArray S dyadicEnergy A d) 1)) :
    ∃ B n, FieldGrowth (originOp A) d B n := by
  obtain ⟨C,hC,hb⟩ := rate_unit S dyadicEnergy A d dyadic_pos h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  exact rate_growth S A d hd (dyadic_pos N) (rate_spread S A d hd hC hN)

theorem rate_small (hd : 0 ≤ d)
    (h : Tendsto (fun n => ‖originOp A (dyadicEnergy n)‖ / dyadicEnergy n ^ d)
      atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), ‖originOp A E‖ ≤ δ * E^d := by
  have h₂ : 0 < (2:ℝ)^d := by positivity
  have hc := div_pos hδ h₂
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hc))
  have hg (n : ℕ) (hn : N ≤ n) :=
    (div_le_iff₀ (Real.rpow_pos_of_pos (dyadic_pos n) d)).mp (hN n hn).le
  filter_upwards [Ioc_mem_nhdsGT (dyadic_pos N)] with E hE
  have he := rate_spread S A d hd hc.le hg E hE.1 hE.2
  rwa [div_mul_cancel₀ δ h₂.ne'] at he

#print axioms XuGap.NativeSchwartz.rate_growth
#print axioms XuGap.NativeSchwartz.rate_envelope
#print axioms XuGap.NativeSchwartz.rate_small
end XuGap.NativeSchwartz
