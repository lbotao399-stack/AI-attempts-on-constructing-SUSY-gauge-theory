import D4Bridge.PeriodWeights

/-! One prescribed set of cofinal periods works for all fixed shifts. The small integral bound is outside the quantifier over shifts of the same period. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

theorem ae_vanish_of_sum (f : ℕ → Ω → ℝ) (meas : ∀ n, Measurable (f n))
    (h : ∀ n, (∫⁻ x, ENNReal.ofReal |f n x| ∂μ) ≤ ENNReal.ofReal (periodWeight n)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0) := by
  have hm (n : ℕ) : Measurable (fun x => ENNReal.ofReal |f n x|) :=
    (continuous_abs.measurable.comp (meas n)).ennreal_ofReal
  have hint : (∫⁻ x, ∑' n, ENNReal.ofReal |f n x| ∂μ) ≤ 1 := by
    rw [lintegral_tsum (fun n => (hm n).aemeasurable), ← periodWeight_mass]
    exact ENNReal.tsum_le_tsum h
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hm) (hint.trans_lt ENNReal.one_lt_top).ne]
    with x hx
  have ss := ENNReal.summable_toReal hx.ne
  simp only [ENNReal.toReal_ofReal (abs_nonneg _)] at ss
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using
    ss.tendsto_atTop_zero)

theorem common_error_periods (e : ℕ → ℕ → Ω → ℝ) (meas : ∀ i j, Measurable (e i j))
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j,
      (∫⁻ x, ENNReal.ofReal |e i j x| ∂μ) ≤ ENNReal.ofReal ε)
    (P : Set ℕ) (live : ∃ᶠ i in atTop, i ∈ P) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ n, k n ∈ P) ∧
      ∀ᵐ x ∂μ, ∀ j, Tendsto (fun n => e (k n) j x) atTop (𝓝 0) := by
  obtain ⟨k,hk,hn⟩ := extraction_forall_of_frequently
    (fun n => live.and_eventually (small _ (periodWeight_pos n)))
  refine ⟨k,hk,fun n => (hn n).1,ae_all_iff.mpr fun j => ?_⟩
  exact ae_vanish_of_sum μ (fun n => e (k n) j) (fun n => meas _ _) (fun n => (hn n).2 j)

#print axioms XuGap.NativeSchwartz.ae_vanish_of_sum
#print axioms XuGap.NativeSchwartz.common_error_periods
end XuGap.NativeSchwartz
