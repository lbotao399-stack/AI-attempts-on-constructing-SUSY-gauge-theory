import D4Bridge.PeriodWeights

/-! Fatou is applied to one weighted exponential, after fixing the cofinal periods. The subsequence of bounded values may depend on the coupling. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

def deficitSum (θ : ℝ) (D : ℕ → Ω → ℝ) (x : Ω) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (periodWeight j) * ENNReal.ofReal (Real.exp (θ * D j x))

theorem deficit_measurable (θ : ℝ) (D : ℕ → Ω → ℝ) (h : ∀ j, Measurable (D j)) :
    Measurable (deficitSum θ D) := by
  exact Measurable.ennreal_tsum fun j => measurable_const.mul
    ((Real.continuous_exp.measurable.comp (measurable_const.mul (h j))).ennreal_ofReal)

theorem deficit_integral (θ : ℝ) (D : ℕ → Ω → ℝ) (h : ∀ j, Measurable (D j))
    (C : ℝ≥0∞) (hC : ∀ j, (∫⁻ x, ENNReal.ofReal (Real.exp (θ * D j x)) ∂μ) ≤ C) :
    (∫⁻ x, deficitSum θ D x ∂μ) ≤ C := by
  have hm (j : ℕ) : Measurable (fun x => ENNReal.ofReal (Real.exp (θ * D j x))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul (h j))).ennreal_ofReal
  unfold deficitSum
  rw [lintegral_tsum (fun j => (measurable_const.mul (hm j)).aemeasurable)]
  calc
    _ ≤ ∑' j, ENNReal.ofReal (periodWeight j) * C := by
      apply ENNReal.tsum_le_tsum
      intro j
      rw [lintegral_const_mul _ (hm j)]
      exact mul_le_mul_of_nonneg_left (hC j) (zero_le _)
    _ = C := by rw [ENNReal.tsum_mul_right, periodWeight_mass, one_mul]

theorem bounded_subsequence_ae (u : ℕ → Ω → ℝ≥0∞) (meas : ∀ n, Measurable (u n))
    (C : ℝ≥0∞) (hfin : C ≠ ∞) (cost : ∀ n, (∫⁻ x, u n x ∂μ) ≤ C) :
    ∀ᵐ x ∂μ, ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ n, u (k n) x < ENNReal.ofReal B := by
  have h : (∫⁻ x, liminf (fun n => u n x) atTop ∂μ) ≤ C :=
    (lintegral_liminf_le meas).trans (liminf_le_of_le (h := fun _ h' =>
      let ⟨i,hi⟩ := h'.exists
      hi.trans (cost i)))
  filter_upwards [ae_lt_top (Measurable.liminf meas) (h.trans_lt (lt_top_iff_ne_top.mpr hfin)).ne]
    with x hx
  let L := liminf (fun n => u n x) atTop
  have hp : L.toReal < L.toReal + 1 := lt_add_one _
  have hL : L < ENNReal.ofReal (L.toReal + 1) := (ENNReal.lt_ofReal_iff_toReal_lt hx.ne).mpr hp
  obtain ⟨k,hk,hall⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (u := fun n => u n x) (f := atTop) (h := hL))
  exact ⟨_,ENNReal.toReal_nonneg.trans_lt hp,k,hk,hall⟩

#print axioms XuGap.NativeSchwartz.deficitSum
#print axioms XuGap.NativeSchwartz.deficit_measurable
#print axioms XuGap.NativeSchwartz.deficit_integral
#print axioms XuGap.NativeSchwartz.bounded_subsequence_ae
end XuGap.NativeSchwartz
