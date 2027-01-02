import MayerSeries.Actual

/-! Absorb the integrated diagonal exponential before summing over finite selections. The price is for the scaled real comparison covariance. -/
namespace XuGap.GeneratedSeries
noncomputable section
open scoped BigOperators

open MeasureTheory
open scoped ENNReal

theorem fourth {γ : Type} [Fintype γ] (x : γ → ℝ)
    (hn : ∀ i, 0 ≤ x i) (hu : ∀ i, x i ≤ 1) {Kc : ℝ} (hp : 0 < Kc) :
    (ENNReal.ofReal ((∏ i, x i)^4 * Real.exp ((8+16*Kc*2)*(∑ i, x i))))^(1/4:ℝ) ≤
      ENNReal.ofReal (∏ i, Real.exp (2+8*Kc)*x i) := by
  have v := RatioWords.absorb x hu hp
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal v)
    (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
  rw [ENNReal.ofReal_pow (Finset.prod_nonneg fun i _ => mul_nonneg (Real.exp_nonneg _) (hn i)),
    ← ENNReal.rpow_natCast_mul]
  norm_num

theorem real_bound {Z : Type} [MeasurableSpace Z] {ν : Measure Z} {f : Z → ℂ}
    {c d r p : ℝ≥0∞} {b : ℝ} (h : Integrable f ν)
    (a : (∫⁻ z, ENNReal.ofReal ‖f z‖ ∂ν) ≤ c * (d * ENNReal.ofReal b * r * p))
    (hc : c ≠ ∞) (hd : d ≠ ∞) (hr : r ≠ ∞) (hp : p ≠ ∞) (hb : 0 ≤ b) :
    (∫ z, ‖f z‖ ∂ν) ≤ (c * (d * r * p)).toReal * b := by
  rw [integral_norm_eq_lintegral_enorm h.1]
  simp only [ofReal_norm] at a
  rw [show c * (d * ENNReal.ofReal b * r * p) = (c * (d * r * p)) * ENNReal.ofReal b by ac_rfl] at a
  refine (ENNReal.toReal_mono (by finiteness) a).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb]

end
end XuGap.GeneratedSeries
#print axioms XuGap.GeneratedSeries.fourth
#print axioms XuGap.GeneratedSeries.real_bound
