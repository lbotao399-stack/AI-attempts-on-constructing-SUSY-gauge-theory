import XuGap.WardDefectIntegrate
import XuGap.WardDefectTail

/-!
# Large signed indices on the original mass-m probability

There is no assumption of four-divisibility. The two possible
exceptional nonzero indices are kept distinct.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.Measured.Sea
namespace XuGap.WardDefect

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ) (p : ℕ) {t : ℝ}

theorem index_bound (hm : 0 < m) (hp : 0 < p) (ht : 0 < t) (hmt : m ≤ t)
    {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ j : ℤ, 0 ≤ f j) {B : ℝ}
    (hc : ∀ j : ℤ, f j * Real.sqrt ((m/t)^j.natAbs) ≤ B) :
    (∫ U, f (indexValue r U) ∂law r m) ≤
      B * WardGram.comparison r.beta m p t r.geometry.n / total r.geometry.n r.beta m := by
  have h1 : Integrable (fun U => density r.beta m U * f (chargeValue r U))
      (linkMeasure r.geometry.n) := by
    letI := links_probability r.geometry.n
    have h := (density_continuous r.beta m r.geometry.even).mul (hf.comp (charge_cont r))
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (U : r.gaugeConfig) :
      density r.beta m U * f (indexValue r U) = density r.beta m U * f (chargeValue r U) := by
    by_cases ha : gaugeDensity r.beta U = 0
    · simp [density,ha]
    rw [charge_agrees r U ha]
  rw [marginal_real r m hm, WardGram.comparison,← integral_const_mul]
  apply div_le_div_of_nonneg_right _ (total_pos _ _ r.geometry.even hm).le
  apply integral_mono (h1.congr (Filter.Eventually.of_forall fun U => (he U).symm))
    ((WardGram.density_integrable _ _ _ _).const_mul B)
  intro U
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [density,WardGram.density,ha]
  have hv := (Complex.re_le_norm _).trans (vacuum_clip r U m ha ht hm.le hmt hp)
  have hw := mul_le_mul_of_nonneg_left hv (hn (indexValue r U))
  rw [← mul_assoc,mul_right_comm] at hw
  have hx := hw.trans (mul_le_mul_of_nonneg_right (hc _) (WardGram.pressure_nonneg _ _ _))
  simp only [density,WardGram.density]
  rw [mul_assoc,mul_comm (vacuum U m).re,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left hx (density_nonneg _ _)

theorem large_charge (hm : 0 < m) (hp : 0 < p) (ht : 0 < t) (hmt : m/t ≤ 1/4) :
    (∫ U, chargedSquare (indexValue r U) ∂law r m) ≤
      16 * (m/t)^2 * WardGram.comparison r.beta m p t r.geometry.n /
        total r.geometry.n r.beta m :=
  index_bound r m p hm hp ht ((div_le_one ht).mp (hmt.trans (by norm_num)))
    charged_continuous (fun j => charged_nonnegative j)
    (fun j => charged_tail j (div_nonneg hm.le ht.le) hmt)

#print axioms XuGap.WardDefect.index_bound
#print axioms XuGap.WardDefect.large_charge

end XuGap.WardDefect
